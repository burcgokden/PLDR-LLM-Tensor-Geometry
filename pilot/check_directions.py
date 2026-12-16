"""Offline verification of the low-rank approximation and extended precision results."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from directions import directions
from diagnostics import COMPETITORS, flags, interventions, responses
import numpy as np

def main():
    values=[]
    for m in range(1,6):
        labels=np.load('ranktwo%d.npz'%m)
        stats=np.load('transfer%d.npz'%m)
        V,ids=directions(m)
        np.testing.assert_array_equal(ids,labels['indices'])
        a=labels['energies']
        assert (a>=0).all()
        np.testing.assert_allclose(a[0],stats['c'],rtol=2e-7,atol=0.)
        stats_test=a/stats['d']
        assert stats_test.max()<=1+1.e-10
        overlap=(V*V[0]).sum((2,3))**2
        values.append(stats_test)
        print(m,'median overlaps',np.median(overlap,axis=1),'min ranktwo overlap',overlap[1].min())
        print('eight-digit median test energy fractions',np.median(stats_test,axis=1))
        print('max relative disagreement',np.max(abs(a[0]/stats['c']-1)))
    values=np.hstack(values)
    for i,key in enumerate(['full','ranktwo','one-row','trace']):
        z=values[i]
        print(key,'median/min/max',np.median(z),min(z),max(z),'above 50%',np.sum(z>.5))
    print('median absolute difference',np.median(abs(values[1]-values[0])))
    L=np.loadtxt('longdouble5.csv',delimiter=',',skiprows=1)
    assert L.shape==(64,2)
    print('model 5 extended RMS, mean TV and maximum TV',np.sqrt(np.mean(L[:,0]**2)),np.mean(L[:,1]),L[:,1].max())
    assert abs(L[:,1].mean()/np.mean(np.load('transfer5.npz')['tv'][:,-1])-1)<.01


def compression():
    rng = np.random.default_rng(35)
    W = rng.standard_normal((29,11))
    W -= W.mean(0)
    L = np.linalg.cholesky(W.T@W/len(W)).T
    direct, packed = [], []
    for _ in range(4):
        S,H = rng.standard_normal((11,5)),rng.standard_normal((5,9))
        R = np.linalg.qr(L@S,mode='r')
        direct.append(W@S@H/np.sqrt(len(W)))
        packed.append(R@H)
    A,B = np.vstack(direct),np.vstack(packed)
    assert A.shape != B.shape
    err = np.linalg.norm(A.T@A-B.T@B)/np.linalg.norm(A.T@A)
    assert err < 1e-13
    print('right Gram',A.shape,B.shape,err)
    # Identical inputs should give zero. A tiny shift can disappear on addition.
    z = np.array([1.,1.])
    p = np.array([.5,.5])
    dz = np.array([2.**-56,0.])
    assert np.array_equal(z+dz,z)
    r = np.expm1(dz)
    tv = (p@abs(r-p@r))/(2*(1+p@r))
    assert tv == 2.**-58
    print('expm1 test',tv)


def check_interventions():
    """Exercise the flag boundaries and verify both aggregate metrics on all masks."""
    assert flags(1, 0, 1, 0, .9) == 'clear'
    assert flags(1, .1, 1, 0, 1) == 'near_replay'
    assert flags(1, 0, 1, 0, .8) == 'precision'
    assert flags(0, 0, 0, 0, 0) == 'zero|near_replay'
    assert flags(1, 0, np.nan, 0, 1) == 'nonfinite'
    assert 'layout' in flags(.8, 0, 1, 0, .9)
    joint = []
    for model in range(1, 6):
        rows = interventions(model)
        assert len(rows) == 15 and rows[-1]['head'] == 'all'
        with np.load(f'replay{model}.npz') as replay:
            np.testing.assert_array_equal(replay['matched_native'], 0)
            assert np.all(replay['mixed_native'] >= 0)
        with np.load(f'extended{model}.npz') as ext:
            assert 0 < float(ext['spacing']) < np.spacing(1.)
            if model == 5:
                saved = np.loadtxt('longdouble5.csv', delimiter=',', skiprows=1)
                joint_calls = np.column_stack((ext['change'][:, -1], ext['tv'][:, -1]))
                np.testing.assert_allclose(saved, joint_calls, rtol=1e-14, atol=0)
        for metric, passing in [('rms', {2,5,7,13}), ('mean_tv', {2,13})]:
            assert rows[-1][metric+'_flag'] == 'clear'
            clear = {r['head'] for r in rows[:-1] if r[metric+'_flag'] == 'clear'}
            assert clear == (set(range(1,15)) if model != 5 else passing)
            for r in rows:
                assert 'nonfinite' not in r[metric+'_flag']
                assert r['matched_native_'+metric] == 0 < r['mixed_native_'+metric]
        joint.append([rows[-1][k] for k in ('matched_rms','matched_mean_tv','matched_max_tv')])
    np.testing.assert_allclose(joint, [[5.54e-5,2.62e-5,2.00e-4], [1.03e-9,3.16e-10,1.57e-9],
                                      [1.45e-11,6.36e-12,4.19e-11], [1.38e-10,4.42e-11,2.27e-10],
                                      [7.85e-14,2.63e-14,1.56e-13]], rtol=.004, atol=0)
    print('All 75 substitutions checked. Model 5 has 10 RMS and 12 TV flags.')


def check_energy():
    items = [responses(model) for model in range(1,6)]
    fields = {k: np.concatenate([item[k] for item in items]) for k in items[0]}
    assert all(x.shape == (70,) and np.isfinite(x).all() for x in fields.values())
    assert fields['zero_calls'].sum() == 0 and fields['calls_below_half'].sum() == 172
    assert np.min(fields['equal_call_fraction']) > .5
    assert np.min(fields['min_deleted']) > .5324
    assert np.max(fields['test_axis_residual']) < 1e-11
    assert (fields['shared_fraction'] > .5).sum() == 52
    assert np.max(fields['rank_one_fraction']) < .5
    np.testing.assert_allclose(
        [np.median(fields[k]) for k in ('equal_call_fraction','energy_concentration',
                                         'rank_one_fraction','shared_fraction')],
        [.867807687,18.59416424,.3148002668,.7506596153], rtol=1e-7)
    np.testing.assert_allclose(
        [fields['min_call_fraction'].min(), fields['largest_call_share'].max(),
         fields['max_deletion_shift'].max()], [.006795255, .411840627, .152029001], atol=1e-7)
    for key, bound, margin in zip(COMPETITORS, [.3465,.5172,.6998],[.1295,.0873,.0408]):
        np.testing.assert_allclose(np.median(fields[key+'_bound']), bound, atol=5e-5)
        np.testing.assert_allclose(np.min(fields[key+'_margin']), margin, atol=5e-5)
    assert fields['bilinear_rank_three_margin'].argmin() == 28
    print('Checked 4,480 call energies, 4,060 article deletions and all one-output bounds.')


if __name__ == '__main__':
    main()
    compression()
    check_energy()
    check_interventions()
