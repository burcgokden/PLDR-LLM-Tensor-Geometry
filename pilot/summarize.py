"""Reconstruct the final-layer response tables offline. Only NumPy is needed."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

import numpy as np
import csv
from diagnostics import interventions, responses, report
from directions import directions
from check_outputs import output_metrics, precision_rows


def main():
    print('Medians over 14 heads. Relative threshold, direct singular values.')
    print('id split ||J||2 rank_1e-3 rank_1e-6 rank_1e-9 stable_rank row_spread max_null max_mixed')
    out=[]
    substitutions, detail = [], []
    for m in range(1,6):
        panel = interventions(m)
        substitutions.extend(panel)
        measures = responses(m)
        measures.update(output_metrics(m))
        measures["selected_row"] = directions(m)[1]+1
        detail.append(measures)
        print(m, 'joint substitution and controls', panel[-1])
        for metric in ('rms', 'mean_tv'):
            print(metric, 'screened heads', [r['head'] for r in panel if r[metric+'_flag'] != 'clear'])
        T=np.load(f'transfer{m}.npz',allow_pickle=False)
        assert T['r'].shape==(14,2079)
        np.testing.assert_allclose((T['r']**2).sum(1),1.,atol=2e-11)
        for split in ['validation','test']:
            L=np.load(f'{split}{m}.npz',allow_pickle=False)
            S=L['s']
            assert S.shape==(14,2079) and (S[:,0]>0).all() and (np.diff(S,axis=1)<=0).all()
            assert L['relative'].shape==(64,14)
            assert L['null'].max()<2.e-13 and L['mixed']<2.e-8
            a,b=('a','b') if split=='validation' else ('c','d')
            np.testing.assert_allclose((S*S).sum(1),T[b],rtol=1.e-10,atol=0.)
            assert np.all(T[a]<=S[:,0]**2*(1+1e-8))
            R=S/S[:,:1]
            counts=[(R>v).sum(1) for v in [1e-3,1e-6,1e-9]]
            sr=(R*R).sum(1)
            print(m,split,*('%0.8g'%np.median(x) for x in [S[:,0],*counts,sr,L['relative']]),
                  '%.4g %.4g'%(L['null'].max(),L['mixed']))
            if split=='validation':
                print('min fraction of top eigenvalue attained by iteration',min(T['a']/S[:,0]**2))
            else:
                Z = np.load(f'ranktwo{m}.npz', allow_pickle=False)
                assert (T['d'] > 0).all()
                fractions = Z['energies'] / T['d']
                singular = np.linalg.svd(directions(m)[0][1], compute_uv=False)[:, :2]
                for i in range(14):
                    out.append([m,i+1,S[i,0],*(x[i] for x in counts),sr[i],T['a'][i]/T['b'][i],
                                T['c'][i]/T['d'][i],np.mean(T['change'][:,i]**2)**.5,np.mean(T['tv'][:,i]),
                                *fractions[1:,i], *singular[i], 1/sr[i]])
        for name in ['tv','change']:
            assert T[name].shape==(64,15) and np.isfinite(T[name]).all() and (T[name]>=0).all()
        gain=T['c']/T['d']
        print('val, test captured energy median, test min/max, mixed joint RMS change, mean TV, max TV',
              *('%.8g'%x for x in [np.median(T['a']/T['b']),np.median(gain),min(gain),max(gain),
                 np.sqrt(np.mean(T['change'][:,-1]**2)),np.mean(T['tv'][:,-1]),np.max(T['tv'][:,-1])]))
    with open('heads_summary.csv','w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        columns = ['model','head','test_smax','r3','r6','r9','stable_rank','validation_fraction',
                    'test_fraction','rms_single_head','mean_tv_single_head',
                    'rank_two_fraction','one_row_fraction','trace_fraction',
                    'rank_two_sigma1','rank_two_sigma2','test_optimum_fraction']
        extra = list(detail[0])
        precision = [key for key in substitutions[0] if key not in ('model','head','mixed_rms','mixed_mean_tv')]
        w.writerow(columns+extra+precision)
        for row in out:
            m, i = row[:2]
            r = substitutions[(m-1)*15+i-1]
            w.writerow(row+[detail[m-1][k][i-1] for k in extra]+[r[k] for k in precision])
    with open('interventions.csv','w',newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(substitutions[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(substitutions)
    rounding = [row for m in range(1,6) for row in precision_rows(m)]
    with open("precision32.csv", "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rounding[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rounding)
    report(detail)
    keys = ("output_fraction", "local_kl_fraction", "validation_constant_gain", "test_constant_gain")
    print("Percentage medians", keys)
    values = np.array([[r[k] for k in keys] for r in detail])
    print(100*np.median(values, axis=2), 100*np.median(values, axis=(0,2)))
    print('median best fraction on test', np.median([row[-1] for row in out]))
    print('binary64 plane projection, leading singular value ranges', np.min(np.array(out)[:, -3:-1], axis=0),
          np.max(np.array(out)[:, -3:-1], axis=0))
    print('held-out directions explaining more than half of test energy (out of 70)',sum(row[8]>.5 for row in out))
    print('leading validation direction median test fraction',np.median([row[8] for row in out]))
    print('binary64 plane projection, median test fraction',np.median([row[11] for row in out]))
if __name__=='__main__':main()
