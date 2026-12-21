module

public import Proofs.Coordinates
public import Proofs.Routing
public import Proofs.Window
public import Proofs.RotaryBias
public import Proofs.NetworkResponse
public import Proofs.Frame
public import Proofs.Postprocess
public import Proofs.Anchor
public import Proofs.ExactResponse
@[expose] public section
noncomputable section
open Matrix

open PLDR.Wires PLDR.Panel Filter Topology
open scoped Matrix.Norms.Elementwise
namespace PLGAVisibility

/-- For an orthonormal perturbation frame perpendicular to Q, the mixed derivative of a smooth
Gram readout is its differential on the symmetric cross term. -/
theorem mixedResponse {S B I F : Type} [Fintype S] [Fintype I] [Fintype B] [DecidableEq B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : Matrix S I ℝ) (U : Matrix S B ℝ) (X Y : Matrix B I ℝ)
    (h : Uᵀ * U = 1) (ho : Qᵀ * U = 0) (f : Mat I → F)
    (hd : ∀ᶠ M in 𝓝 (Qᵀ * Q), DifferentiableAt ℝ f M)
    (hc : ContinuousAt (fderiv ℝ f) (Qᵀ * Q)) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      let Z := Q + U * (s • X + t • Y)
      f (Zᵀ * Z)) 0)
      (fderiv ℝ f (Qᵀ * Q) (Xᵀ * Y + Yᵀ * X)) 0 := by
  exact gram_response Q U X Y h ho f hd hc

/-- Distinct real nodes make the augmented cyclic measurement injective on the full symmetric
coordinate space. -/
theorem cyclicInjective {d : ℕ} [NeZero d] (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x) :
    Function.Injective (cyclic x).mulVec := by
  exact PLDR.Panel.full hd x hx

/-- A linear array with d readings per call and one scalar constraint can be injective only
with at least floor(d/2)+1 calls. -/
theorem callMinimum {d : ℕ} [NeZero d] (hd : 3 ≤ d) (k : ℕ) (M : Matrix (Outputs d k) (Coords d) ℝ)
    (hM : Function.Injective M.mulVec) : d/2+1 ≤ k := by
  exact minimal hd k M hM

/-- An entrywise real analytic family is injective on an open dense set if a sequence of left
transforms converges to the cyclic array. -/
theorem analyticTransfer {d : ℕ} [NeZero d] {Θ J : Type} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x)
    (A : Θ → Matrix J (Coords d) ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun y => A y i j) θ)
    (u : ℕ → Θ) (L : ℕ → Matrix (Outputs d (d/2+1)) J ℝ)
    (ht : Tendsto (fun n => L n * A (u n)) atTop (𝓝 (cyclic x))) :
    IsOpen {y | Function.Injective (A y).mulVec} ∧ Dense {y | Function.Injective (A y).mulVec} := by
  exact generic_panel hd x hx A ha u L ht

/-- For a symmetric matrix of total sum zero, vanishing centered entries along the anchor row
off the diagonal and at least one orientation of each remaining pair, including the
remaining diagonal, force zero. -/
theorem anchorKernel {I : Type} [Fintype I] [DecidableEq I] (o : I)
    (L : Mat I) (hs : Lᵀ = L) (ht : ∑ i, ∑ j, L i j = 0)
    (ha : ∀ j, j ≠ o → (L * (1 - average I)) o j = 0)
    (hp : ∀ i j, i ≠ o → j ≠ o →
      (L * (1 - average I)) i j = 0 ∨ (L * (1 - average I)) j i = 0) :
    L = 0 := by
  exact anchor_kernel o L hs ht ha hp

/-- With d minus one readings per call, the dimension inequality has the exact threshold
floor((d+3)/2). -/
theorem narrowCount (d k : ℕ) (hd : 3 ≤ d) :
    (d+1).choose 2 - 1 ≤ k*(d-1) ↔ (d+3)/2 ≤ k := by
  exact anchor_minimal d k hd

open PLDR.Visible PLDR.Metric PLDR.Narrow
open PLDR.Metric.Readout

/-- The first differential vanishes and half the mixed derivative equals the differential on the centered symmetric projection. Constant-shift invariance is explicit. -/
theorem centeredResponse {B I F : Type} [Fintype B] [Fintype I] [Nonempty I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Mat I → F) (D : Mat I)
    (hd : ∀ᶠ M in 𝓝 D, DifferentiableAt ℝ f M)
    (hc : ContinuousAt (fderiv ℝ f) D)
    (hi : ∀ t : ℝ, f (D+t • average I) = f D) :
    HasFDerivAt (fun Z : Matrix B I ℝ => f (D + Zᵀ * Z)) (0 : Matrix B I ℝ →L[ℝ] F) 0 ∧
    ∀ X Y : Matrix B I ℝ,
      (2:ℝ)⁻¹ • deriv (fun s : ℝ => deriv (fun t : ℝ =>
        let Z := s • X + t • Y
        f (D + Zᵀ * Z)) 0) 0 = fderiv ℝ f D (project (Xᵀ * Y)) := by
  exact ⟨zero_response f D hd.self_of_nhds,mixed f D hd hc hi⟩

/-- The symmetric space perpendicular to the constant matrix has one fewer dimension than the unordered-pair space. -/
theorem centeredDimension {I : Type} [Fintype I] [Nonempty I] :
    Module.finrank ℝ (space I) = (Fintype.card I + 1).choose 2 - 1 := by
  exact dimension

/-- Allowing arbitrary linear maps at all three sites, mutual restriction holds exactly when the projected Jacobian has full rank. -/
theorem reversible {B I F : Type} [Fintype B] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup F] [Module ℝ F] [Nonempty B] (J : Mat I →ₗ[ℝ] F) :
    (restricts (centered (B := B) (I := I)) (response J) ∧
      restricts (response (B := B) J) centered) ↔
    Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1 := by
  exact criterion J

/-- Full rank forces agreement of every ordinary price monotone under the two sitewise restrictions. -/
theorem priceEquality {B I F : Type} [Fintype B] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup F] [Module ℝ F] (J : Mat I →ₗ[ℝ] F)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1)
    (p : (Matrix B I ℝ → Matrix B I ℝ → Mat I) → ℝ)
    (q : (Matrix B I ℝ → Matrix B I ℝ → F) → ℝ)
    (hp : ∀ X Y, restricts X Y → q Y ≤ p X)
    (hq : ∀ X Y, restricts Y X → p X ≤ q Y) :
    p centered = q (response J) := by
  exact prices J h p q hp hq

/-- Full rank gives identical feasible auxiliary dimensions at each regrouped tensor power for the two coefficient arrays. -/
theorem sameWireSizes {B I F : Type} [Fintype B] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup F] [Module ℝ F] [DecidableEq B] (J : Mat I →ₗ[ℝ] F)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1) (N m : ℕ) :
    PLDR.Visible.wire (response (B := B) J) N m ↔ PLDR.Visible.wire (centered (B := B) (I := I)) N m := by
  exact cost J h N m

/-- An injective differential factoring through k rows of b numbers each requires at least the dimension of the quotient. -/
theorem throughCalls {I F : Type} [Fintype I] [Nonempty I] [AddCommGroup F] [Module ℝ F]
    (k b : ℕ) (A : space I →ₗ[ℝ] (Fin k → Fin b → ℝ))
    (D : (Fin k → Fin b → ℝ) →ₗ[ℝ] F) (h : Function.Injective (D.comp A)) :
    (Fintype.card I + 1).choose 2 - 1 ≤ k*b := by
  exact per_call k b A D h

/-- The dimension inequality with all feature columns gives the threshold floor of half the width plus one. -/
theorem wideCount (d k : ℕ) (hd : 3 ≤ d) :
    (d+1).choose 2 - 1 ≤ k*d ↔ d/2+1 ≤ k := by
  exact call_count d k hd

/-- At the fewest calls with full score rows, the dimension inequality gives the sharp arithmetic thresholds for model width and vocabulary. -/
theorem modelAndVocab (d D v : ℕ) (hd : 3 ≤ d) (hm : d ∣ D) :
    (d+1).choose 2 - 1 ≤ (d/2+1)*min d (min (D-1) (v-1)) ↔
      (if d%2 = 0 then d else 2*d) ≤ D ∧ d+d%2 ≤ v := by
  exact model_minimum d D v hd hm

/-- At maximal query rank, a frame of positive size r requires at least d + r rows in the enumerated query matrix of width d. -/
theorem windowBound (a d ν : ℕ) (hν : 1 ≤ ν) (Q : Matrix (Fin a) (Fin d) ℝ)
    (hQ : Q.rank = min a d)
    (U : Matrix (Fin a) (Fin ν) ℝ) (h : Uᵀ * U = 1) (ho : Qᵀ * U = 0) :
    d+ν ≤ a := by
  exact window_size a d ν hν Q hQ U h ho

/-- The explicit Vandermonde panel with one inactive column is injective after adding the scalar constraint, including two active columns. -/
theorem anchorArray {q : ℕ} [NeZero q] (hq : 2 ≤ q) (x : ZMod q → ℝ) (hx : Function.Injective x) :
    Function.Injective (array x).mulVec := by
  exact PLDR.Narrow.injective hq x hx

/-- For either tying choice and any nonempty stack of positive floors, the normalized score-row differential converges to the masked centered row test. -/
theorem activationLimit {I : Type} [Fintype I] [Nonempty I] (es : List ℝ) (hne : es ≠ []) (h : ∀ e ∈ es, 0 < e)
    (t : Bool) (mask : I → I → Bool) (δ : ℝ) (a : I) (probe : I → ℝ)
    (L : Mat I) (D : ℕ → Mat I) (hD : ∀ i, Tendsto (fun n => D n i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, probe i * fderiv ℝ (entry es t (mask i a) δ a) (D n i) (L i))
      atTop (𝓝 (slope * gain es *
        ∑ i, if mask i a then probe i * removeMean (L i) a else 0)) := by
  exact PLDR.Metric.limit es hne h t mask δ a probe L D hD

/-- With the cyclic bias or exponent mask, the normalized metric differential has independent columns for all sufficiently small native Grams along the sequence. -/
theorem wideWitness {d : ℕ} [NeZero d] (hd : 3 ≤ d) (es : List ℝ) (hne : es ≠ [])
    (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ) (x : ZMod d → ℝ)
    (hx : Function.Injective x) (D : ℕ → Fin (d/2+1) → Mat (ZMod d))
    (hD : ∀ j i, Tendsto (fun n => D n j i) atTop (𝓝 0)) :
    Tendsto (cyclicPanel es t δ x D) atTop (𝓝 (cyclic x)) ∧
    ∀ᶠ n in atTop, Function.Injective (cyclicPanel es t δ x D n).mulVec := by
  exact cyclic_witness hd es hne he t δ x hx D hD

/-- The corresponding metric differential with one inactive column converges to the anchor array and is eventually injective. -/
theorem narrowWitness {q : ℕ} [NeZero q] (hq : 2 ≤ q) (es : List ℝ) (hne : es ≠ [])
    (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ) (x : ZMod q → ℝ)
    (hx : Function.Injective x) (D : ℕ → Option (Fin (q/2+1)) → Mat (Feature q))
    (hD : ∀ j i, Tendsto (fun n => D n j i) atTop (𝓝 0)) :
    Tendsto (anchorPanel es t δ x D) atTop (𝓝 (array x)) ∧
    ∀ᶠ n in atTop, Function.Injective (anchorPanel es t δ x D n).mulVec := by
  exact anchor_witness hq es hne he t δ x hx D hD

/-- Positive mass on the zero symbol and all active symbols yields invertible key-value covariance when the relative orthogonal rotation has no minus-one eigenvector. -/
theorem keyCovariance {I : Type} [Fintype I] [DecidableEq I]
    (R : Mat I) (hR : Rᵀ * R = 1)
    (hn : ∀ x : I → ℝ, R *ᵥ x = -x → x = 0) (rep : I → Bool)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i < 1) :
    IsUnit (keys R rep * (Matrix.diagonal p - vecMulVec p p)) := by
  exact covariance R hR hn rep p hp hs

/-- Compressing two radial factors with a shared radial direction to an isometric key span preserves injectivity. -/
theorem suffixCompression {T I : Type} [Fintype T] [Fintype I] [DecidableEq I]
    (E : Matrix T I ℝ) (hE : Eᵀ * E = 1) (x : T → ℝ)
    (e f : ℝ) (he : 0 < e) (hf : 0 < f) (z : I → ℝ)
    (hz : Eᵀ *ᵥ radial f x (radial e x (E *ᵥ z)) = 0) : z = 0 := by
  exact suffix E hE x e f he hf z hz

/-- An analytic matrix family is generically injective when its transformed values factor through a panel and a postprocessing map with injective limits. -/
theorem postprocessed {W K J H Θ : Type} [Fintype W] [Fintype K] [Fintype J] [Fintype H]
    [DecidableEq W] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (A : Θ → Matrix J W ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => A x i j) θ)
    (Y : ℕ → Matrix K W ℝ) (M : Matrix K W ℝ)
    (hy : Tendsto Y atTop (𝓝 M)) (hm : Function.Injective M.mulVec)
    (u : ℕ → Θ) (L : ℕ → Matrix H J ℝ) (B : ℕ → Matrix H K ℝ) (P : Matrix H K ℝ)
    (hb : Tendsto B atTop (𝓝 P)) (hp : Function.Injective P.mulVec)
    (hf : ∀ᶠ n in atTop, L n * A (u n) = B n * Y n) :
    IsOpen {θ | Function.Injective (A θ).mulVec} ∧ Dense {θ | Function.Injective (A θ).mulVec} := by
  exact generic_output A ha Y M hy hm u L B P hb hp hf

/-- Every query matrix of width d with at least d + r rows admits an orthonormal left-null frame with r columns. The Gram increment equals the probe Gram. -/
theorem orthogonalFrame (a d ν : ℕ) (h : d+ν ≤ a) (Q : Matrix (Fin a) (Fin d) ℝ) :
    ∃ U : Matrix (Fin a) (Fin ν) ℝ, Uᵀ * U = 1 ∧ Qᵀ * U = 0 ∧
      ∀ Z : Matrix (Fin ν) (Fin d) ℝ,
        (Q+U*Z)ᵀ * (Q+U*Z) = Qᵀ * Q + Zᵀ * Z := by
  exact frame a d ν h Q

/-- The complex Vandermonde witness gives maximal rank on an open dense set of the analytic query family. A positive frame size r then requires at least d + r enumerated rows. -/
theorem genericWindow {a d : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (Q : Θ → Matrix (Fin a) (Fin d) ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => Q x i j) θ)
    (u : Θ) (nodes c : Fin d → ℂ) (b : Fin d → Fin d → ℂ)
    (hin : Function.Injective nodes) (hc : ∀ j, c j ≠ 0)
    (h : ∀ i j, ∑ k, b j k * (Q u i k : ℂ) = c j * nodes j ^ i.val) :
    ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, (Q θ).rank = min a d ∧
      ∀ (ν : ℕ), 1 ≤ ν → ∀ U : Matrix (Fin a) (Fin ν) ℝ,
        Uᵀ * U = 1 → (Q θ)ᵀ * U = 0 → d+ν ≤ a := by
  exact generic_windows Q ha u nodes c b hin hc h

/-- A centered orthonormal embedding and shared query, key and value projections yield an injective centered logit differential for the explicit cyclic decoder. -/
theorem decoderWitness {d M : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1) :
    ∃ E : Matrix (Fin M) (Symbol d) ℝ, Eᵀ * E = 1 ∧ (∀ k, ∑ i, E i k = 0) ∧
    ∃ Q K V : Matrix (ZMod d) (Fin M) ℝ, ∀ L ∈ space (ZMod d),
      (∀ j i, DifferentiableAt ℝ (fun s => decoder E bs es t δ e f ρ ν R Q K V j L s i) 0) ∧
      ((∀ j i, deriv (fun s => decoder E bs es t δ e f ρ ν R Q K V j L s i) 0 = 0) →
        L = 0) := by
  exact native_witness hd hm bs es hbs hne hes t δ e f ρ he hf ν R hr

/-- The explicit cyclic decoder has an injective centered Gram derivative on an open dense set of embeddings and shared projections. -/
theorem genericDecoder {d M : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1) :
    let A := responseFamily M bs es t δ e f ρ ν R
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by
  exact generic_native hd hm bs es hbs hne hes t δ e f ρ he hf ν R hr

/-- Generic injectivity passes to an analytic family that realizes the decoder outputs on the selected symbols up to a common shift. -/
theorem genericExtension {d M : ℕ} [NeZero d] {Θ O : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype O] (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1)
    (A : Probe d × O → Θ × Mat (ZMod d) → ℝ)
    (ha : ∀ j θ, AnalyticAt ℝ (A j) (θ,0))
    (ι : (Option (ZMod d) ⊕ Probe d) ↪ O)
    (hs : ∀ E : Matrix (Fin M) (Symbol d) ℝ, Eᵀ * E = 1 → (∀ k, ∑ i, E i k = 0) →
      ∀ Q K V : Matrix (ZMod d) (Fin M) ℝ, ∃ θ : Θ,
      ∀ j L (s : ℝ), ∃ c : ℝ, ∀ i, A (j,ι i) (θ,s • L) =
        decoder E bs es t δ e f ρ ν R Q K V j L s i + c) :
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by
  exact generic_extension hd hm bs es hbs hne hes t δ e f ρ he hf ν R hr A ha ι hs

/-- For arbitrary fixed hidden states and distinct rotary nodes the affine query projection generically has maximal rank. Repeated hidden states are allowed. -/
theorem affineWindow {a d M : ℕ} (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (H : Matrix (Fin a) (Fin M) ℝ) :
    ∃ G : Set (Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ)), IsOpen G ∧ Dense G ∧
      ∀ p ∈ G, (Rotary.affine freq H p).rank = min a d ∧
      ∀ (ν : ℕ), 1 ≤ ν → ∀ U : Matrix (Fin a) (Fin ν) ℝ,
        Uᵀ * U = 1 → (Rotary.affine freq H p)ᵀ * U = 0 → d+ν ≤ a := by
  exact Rotary.affine_windows freq hd H

/-- For analytic hidden states and distinct rotary nodes, one open dense set works for every positive frame size r. A frame exists there exactly when the query matrix has at least d + r rows. -/
theorem allFrames {a d M : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (H : Rotary.Model Θ d M → Matrix (Fin a) (Fin M) ℝ)
    (ha : ∀ i j p, AnalyticAt ℝ (fun y => H y i j) p) :
    ∃ G : Set (Rotary.Model Θ d M), IsOpen G ∧ Dense G ∧
      ∀ p ∈ G, (Rotary.earlier freq H p).rank = min a d ∧
        ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Rotary.earlier freq H p) ν ↔ d + ν ≤ a) := by
  exact Rotary.generic_frame_iff freq hd H ha

open PLDR.Metric.Reuse

/-- The repeated cyclic panel has an injective centered Gram derivative on an open dense set of embeddings and shared projections including a query bias. -/
theorem repeatedCyclic {d M ν : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (ZMod d)) (hr : Reuse.rotations d R) (p : Floors) (hp : p.valid) :
    let r := cyclicLayout d ν hd p.tied R
    IsOpen (Reuse.full r p M pickMask) ∧ Dense (Reuse.full r p M pickMask) := by
  exact cyclic_schedule hd hm hn R hr p hp

/-- The anchor panel has generic full rank with one unused feature coordinate and includes the zero-symbol endpoint when there are two positive symbols. -/
theorem repeatedAnchor {q M ν : ℕ} [NeZero q] (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (Feature q)) (hr : Reuse.rotations q R) (p : Floors) (hp : p.valid) :
    let r := anchorLayout q ν hq p.tied R
    IsOpen (Reuse.full r p M narrowMask) ∧ Dense (Reuse.full r p M narrowMask) := by
  exact anchor_schedule hq hm hn R hr p hp

open PLDR.Metric.Network PLDR.Metric.Readout

/-- For either tying choice and any vocabulary containing the specified symbols, the assigned panel has generically injective centered logit differential. -/
theorem networkDistinct {d M ν : ℕ} [NeZero d] {Θ O H : Type}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype O] [Fintype H]
    (hd : 3 ≤ d) (hm : 2*d ≤ M) (hn : 2 ≤ ν) (p : Floors) (hp : p.valid)
    (ι : Alphabet d ↪ O) (R : ℕ → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1)
    (W : Θ → Weights (ZMod d) O H M) (F : Θ → Branches (ZMod d) (Probe d) (Position d) H M)
    (hw : free p W) (h : Regular W F) :
    let A : Symbol d → Mat (ZMod d) :=
      Sum.elim (fun i => R (ν+i.val)) (fun j => R (ν+d+(if p.tied then j.val else 0)))
    let Z := logit p (distinct p ι ν A R) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by
  intro A
  have ha (k) : A k * (A k)ᵀ = 1 := by cases k <;> exact hr _
  exact distinct_generic p ι ν A R hd hm hp ha W F hw
    (Network.analytic p _ hp (distinct_allowed p ι ν (by omega) A R) h)

/-- The repeated cyclic panel has generic full rank in the analytic residual network with at least one more model coordinate than feature coordinates. -/
theorem networkCyclic {d M ν : ℕ} [NeZero d] {Θ H : Type}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype H]
    (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν) (p : Floors) (hp : p.valid)
    (R : ℕ → Mat (ZMod d)) (hr : Reuse.rotations d R)
    (W : Θ → Weights (ZMod d) (Option (ZMod d)) H M)
    (F : Θ → Branches (ZMod d) (Probe d) (Slot (ZMod d)) H M)
    (hw : free p W) (h : Regular W F) :
    let Z := logit p (repeatPanel (cyclicLayout d ν hd p.tied R)) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by
  have hv : (cyclicLayout d ν hd p.tied R).valid :=
    schedule_valid _ (by omega) _ _ Fin.val_injective (by intro i; have := i.isLt; omega) _ hr
  exact cyclic_network p hd hm hn R hr hp W F hw
    (Network.analytic p _ hp (repeat_allowed _ hv) h)

/-- With one unused feature coordinate, the anchor panel has generic full rank even at one head and the smallest prescribed vocabulary. -/
theorem networkAnchor {q M ν : ℕ} [NeZero q] {Θ H : Type}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype H]
    (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν) (p : Floors) (hp : p.valid)
    (R : ℕ → Mat (Feature q)) (hr : Reuse.rotations q R)
    (W : Θ → Weights (Feature q) (Option (ZMod q)) H M)
    (F : Θ → Branches (Feature q) (Option (Fin (q/2+1))) (Slot (ZMod q)) H M)
    (hw : free p W) (h : Regular W F) :
    let Z := logit p (repeatPanel (anchorLayout q ν hq p.tied R)) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by
  have hv : (anchorLayout q ν hq p.tied R).valid :=
    schedule_valid _ (by omega) _ _ anchor_inj (by rintro (_|j) <;> simp [anchorOrder]; omega) _ hr
  exact anchor_network p hq hm hn R hr hp W F hw
    (Network.analytic p _ hp (repeat_allowed _ hv) h)

/-- Every injective panel satisfies the simultaneous score, centered model dimension and centered vocabulary bounds at every choice of weights. -/
theorem networkBound {I C T O H Θ : Type} {M : ℕ} [NeZero M]
    [Fintype I] [Nonempty I] [Fintype H] [Fintype C] [Fintype O] [Nonempty O]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T) (hr : Allowed r)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (h : Regular W F) (θ : Θ) (hi : Function.Injective (jac (logit p r W F) θ)) :
    (Fintype.card I+1).choose 2-1 ≤
      Fintype.card C * min (Fintype.card I) (min (M-1) (Fintype.card O-1)) := by
  exact bottleneck p hp r hr W F h θ hi

/-- The first metric output matrix must vanish at the evaluation parameter. Under the stated hypotheses the first derivative vanishes and half the mixed derivative equals the projected Gram differential. -/
theorem networkResponse {I C T O H Θ B : Type} {M : ℕ}
    [Fintype I] [Nonempty I] [Fintype H] [Fintype C] [Fintype O] [Fintype B]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T) (hr : Allowed r)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (h : Regular W F) (θ : Θ) (hw : ((W θ).metric 0).out = 0) :
    let f := Network.response p r W F θ
    HasFDerivAt (fun Z : Matrix B I ℝ => f (Zᵀ * Z))
      (0 : Matrix B I ℝ →L[ℝ] (C × O → ℝ)) 0 ∧
    ∀ X Y : Matrix B I ℝ,
      (2:ℝ)⁻¹ • deriv (fun s : ℝ => deriv (fun t : ℝ =>
        let Z := s • X + t • Y
        f (Zᵀ * Z)) 0) 0 = fderiv ℝ f 0 (project (Xᵀ * Y)) := by
  exact network_response p r W F hp hr h θ hw

/-- The concrete adjacent rotations act on the reindexed vector by the prescribed two-coordinate formula, fix the unpaired coordinate and are orthogonal. -/
theorem adjacentRotation {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (n : ℕ) :
    let R := Rotary.planes e freq n
    R * Rᵀ = 1 ∧ ∀ (v : I → ℝ) (i : I), (R *ᵥ v) i = Rotary.turn freq n (v ∘ e.symm) (e i) := by
  exact ⟨Rotary.planes_orthogonal e freq n,Rotary.planes_apply e freq n⟩

/-- The adjacent rotations satisfy the repeated-panel rotation laws under the stated exclusion of the eigenvalue minus one at positive offsets. -/
theorem adjacentReuse {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (q : ℕ) (hq : q ≤ d)
    (h : ∀ k, 1 ≤ k → k ≤ d → ∀ z : Fin d → ℝ, Rotary.turn freq k z = -z → z = 0) :
    Reuse.rotations q (Rotary.planes e freq) := by
  exact Rotary.planes_rotations e freq q hq h

/-- With free weights, regularity and the stated rotations with distinct nodes, the enumerated query matrices simultaneously have maximal rank and the exact positive frame threshold on one open dense set. Slot lookups may repeat. -/
theorem networkFrames {d M : ℕ} {I C T O H Θ : Type}
    [Fintype I] [DecidableEq I] [Fintype H] [Fintype C]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (hw : free p W) (h : Regular W F)
    (a : C → ℕ) (pos : ∀ j, Fin (a j) → T)
    (hr : ∀ j i, r.rot j (pos j i) = Rotary.planes e freq i.val) :
    let Q (θ : Θ) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
      Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i) (e.symm k)
    ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, ∀ j, (Q θ j).rank = min (a j) d ∧
      ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by
  exact all_network_frames e freq hd p hp r W F hw h a pos hr

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1600000 in
/-- The independent weights realize the required settings and fix the first metric output matrix to zero at every parameter. The two SwiGLU blocks per metric residual unit, gated suffix and stated earlier and parallel branches satisfy the regularity hypotheses. -/
theorem trainableWeights {I O H C T Ξ : Type} {M : ℕ}
    [Fintype I] [DecidableEq I] [Fintype O] [Fintype H]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (p : Floors) (prior : Train I O H Ξ M p → C → T → ℕ → (Fin M → ℝ) → H → ℝ)
    (other : Train I O H Ξ M p → C → H → ℝ)
    (hb : ∀ j u n i, Built fun y : Train I O H Ξ M p × (Fin M → ℝ) =>
      prior y.1 j u n y.2 i)
    (ho : ∀ j i, Built fun t => other t j i) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    free p W ∧ Regular W (branches p prior other) ∧
    ∀ x, ((W x).metric 0).out = 0 := by
  exact trainable p prior other hb ho

theorem exactResponse {B K F : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype K] [DecidableEq K] [AddCommGroup F] [Module ℝ F]
    (J : Mat (Option K) →ₗ[ℝ] F) (d N m : ℕ)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space (Option K)).subtype)) =
      (Fintype.card (Option K) + 1).choose 2 - 1) :
    PLDR.Visible.wire (response (B := B) J) N m ↔
      ⌈(((d+2 : ℕ) : ℝ)^2 / (((d+2)*(d+3)/2-1:ℕ) : ℝ))^N⌉₊ ≤ m := by
  rw [PLDR.Bridge.response_iff J h]
  have b := PLDR.Wires.ScalarExtension.all_powers (PLDR.Bridge.Words B N) d N true hd hw
  have e := PLDR.Wires.ScalarExtension.ceil_real d N true
  exact (b.2 m).trans (by rw [e]; rfl)

theorem repeatedOrder {q : ℕ} [NeZero q] {C I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (t : Bool) (ord : C → ℕ) (hl : ∀ j, ord j ≤ q)
    (R : ℕ → Mat I) (hr : rotations q R) (j : C) :
    OrderedCall (repeatPanel (schedule q n t ord R)) R j (endPos q n t (ord j)) := by
  exact repeated_order n t ord hl R hr j

theorem distinctOrder {d : ℕ} [NeZero d] {O : Type}
    (p : Floors) (ι : Alphabet d ↪ O) (ν : ℕ)
    (R : ℕ → Mat (ZMod d)) (j : Probe d) :
    OrderedCall (distinct p ι ν (forSymbol ν p.tied R) R) R j (endPos d ν p.tied j.val) := by
  exact distinct_order p ι ν R j

theorem orderedFrames {d : ℕ} {I C T O : Type} [Fintype I] [DecidableEq I]
    {M : ℕ} {H Θ : Type} [Fintype H] [Fintype C]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (hw : free p W) (h : Regular W F)
    (a : C → ℕ) (order : ∀ j, OrderedCall r (Rotary.planes e freq) j (a j)) :
    ∃ pos : C → ℕ → T, (∀ j, (∀ k < a j, r.rot j (pos j k) = Rotary.planes e freq k) ∧
       (∀ f, r.total j f = (∑ k ∈ Finset.range (a j), f (pos j k)) + f (r.endpoint j))) ∧
      let Q (θ : Θ) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
        Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i.val) (e.symm k)
      ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, ∀ j, (Q θ j).rank = min (a j) d ∧
        ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by
  exact from_order e freq hd p hp r W F hw h a order

end PLGAVisibility

namespace PLGAVisibility
open PLDR PLDR.Wires PLDR.Metric PLDR.Metric.Network PLDR.Metric.Network.Routing
open PLDR.Metric.Readout PLDR.Metric.Reuse PLDR.Narrow PLDR.Visible
open scoped Matrix.Norms.Elementwise ContDiff
set_option synthInstance.maxSize 1500

variable {I O C T H : Type} {M : ℕ} [Fintype I] [DecidableEq I] [Fintype O] [Fintype H]
    (r : Network.Panel I O C T) (mask : Mask C T) (j : C)
    {Ξ : Type} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (p : Floors) (R : Routes (Train I O H Ξ M p) I O H M)

omit [DecidableEq I] in
theorem routedStates (x : Train I O H Ξ M p) (u : T) :
    Network.state p (independent p x) (routed r mask p R x) r j u =
      history r mask j R (independent p) x p.before u := by
  exact routed_states r mask j p R x u

theorem routedTraining (hp : p.valid) (hr : Allowed r) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    free p W ∧ Regular W (routed r mask p R) ∧ ∀ x, ((W x).metric 0).out = 0 := by
  exact routed_training r mask p R hp hr

theorem routedDimension [Nonempty I] [Nonempty O] [NeZero M] [Fintype C]
    (hp : p.valid) (hr : Allowed r) (x : Train I O H Ξ M p)
    (hi : Function.Injective (jac (logit p r (independent p) (routed r mask p R)) x)) :
    (Fintype.card I+1).choose 2-1 ≤
      Fintype.card C * min (Fintype.card I) (min (M-1) (Fintype.card O-1)) := by
  exact dimension_bound r mask p R hp hr x hi

theorem routedFrames [Fintype C] {d : ℕ} (hp : p.valid) (hr : Allowed r)
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (a : C → ℕ) (order : ∀ j, OrderedCall r (Rotary.planes e freq) j (a j))
    (obs : Observable r mask p R) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    let F := routed r mask p R
    ∃ pos : C → ℕ → T, (∀ j, (∀ k < a j, r.rot j (pos j k) = Rotary.planes e freq k) ∧
       (∀ f, r.total j f = (∑ k ∈ Finset.range (a j), f (pos j k)) + f (r.endpoint j))) ∧
      let Q (θ : Train I O H Ξ M p) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
        Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i.val) (e.symm k)
      ∃ G : Set (Train I O H Ξ M p), IsOpen G ∧ Dense G ∧ ∀ θ ∈ G,
        Function.Injective (jac (logit p r W F) θ) ∧
        ∀ j, (Q θ j).rank = min (a j) d ∧
          ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by
  exact simultaneous r mask p R hp hr e freq hd a order obs

variable {d q ν : ℕ} [NeZero d] [NeZero q]

theorem routedDistinct (hd : 3 ≤ d) (hm : 2*d ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (ι : Alphabet d ↪ O) (U : ℕ → Mat (ZMod d)) (hu : ∀ k, U k * (U k)ᵀ = 1)
    (m : Mask (Probe d) (Position d)) (P : Model (ZMod d) O H Ξ M p) :
    Observable (distinct p ι ν (forSymbol ν p.tied U) U) m p P := by
  exact distinct_visibility p hd hm hn hp ι U hu m P

theorem routedCyclic (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (U : ℕ → Mat (ZMod d)) (hu : rotations d U)
    (m : Mask (Probe d) (Slot (ZMod d))) (P : Model (ZMod d) (Option (ZMod d)) H Ξ M p) :
    Observable (repeatPanel (cyclicLayout d ν hd p.tied U)) m p P := by
  exact cyclic_visibility p hd hm hn hp U hu m P

theorem routedAnchor (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (U : ℕ → Mat (Feature q)) (hu : rotations q U)
    (m : Mask (Option (Fin (q/2+1))) (Slot (ZMod q)))
    (P : Model (Feature q) (Option (ZMod q)) H Ξ M p) :
    Observable (repeatPanel (anchorLayout q ν hq p.tied U)) m p P := by
  exact anchor_visibility p hq hm hn hp U hu m P

end PLGAVisibility

namespace PLGAVisibility
open PLDR.Metric
variable {I : Type} [Fintype I] [Nonempty I]

lemma removeMean_sub (x : I → ℝ) (a : ℝ) :
    removeMean (fun i => x i - a) = removeMean x := by
  funext i
  have hd : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [removeMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hd]
  ring

/-- Centered logits, centered log probabilities and all pairwise log odds determine each other. -/
theorem logOdds (x : I → ℝ) :
    let p := fun i => Real.exp (x i) / ∑ k, Real.exp (x k)
    removeMean (fun i => Real.log (p i)) = removeMean x ∧
    (∀ i j, Real.log (p i / p j) = removeMean x i - removeMean x j) ∧
    ∀ i, removeMean x i = (∑ j, Real.log (p i / p j)) / Fintype.card I := by
  intro p
  have hz : 0 < ∑ k, Real.exp (x k) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp (i : I) : p i ≠ 0 := (div_pos (Real.exp_pos _) hz).ne'
  have hl (i : I) : Real.log (p i) = x i - Real.log (∑ k, Real.exp (x k)) := by
    unfold p; rw [Real.log_div (Real.exp_pos (x i)).ne' hz.ne', Real.log_exp]
  have ho (i j : I) : Real.log (p i / p j) = x i - x j := by
    rw [Real.log_div (hp i) (hp j), hl, hl]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hl]
    exact removeMean_sub _ _
  · intro i j
    rw [ho, removeMean, removeMean]
    ring
  · intro i
    have hd : (Fintype.card I : ℝ) ≠ 0 := by positivity
    simp only [ho, removeMean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hd]

end PLGAVisibility
