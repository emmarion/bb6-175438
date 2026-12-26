From L3 Require lin3e20_zone lin3e221_loop lin3e236_fresh lin3e251_deposit lin3e252_class lin3e253_space lin3e253_transfer lin3e261_last lin3e262_exact lin3e262_seed lin3e273_birth lin3e27_cert lin3e27_geo lin3e369_depth lin3e378_visit lin3e386_row lin3e39_inst lin3e39_link lin3e40_w4 lin3e41_fin lin3e41_tow lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e39_inst lin3e221_loop lin3e369_depth lin3e20_zone lin3e236_fresh lin3e378_visit lin3e386_row lin3e253_transfer lin3e253_space lin3e252_class lin3e41_tow lin3e261_last lin3e262_exact lin3e262_seed lin3e27_cert lin3e27_geo lin3e39_link lin3e273_birth lin3e251_deposit lin3e40_w4 lin3e9_inv.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shift_first ka v : (3<=ka)%nat -> allows4 ka v ->
 Firstd (highD ka) (update4 ka v) [].
Proof.
 intros K ((C & Low & V) & _).
 change (0<=vL (lamT 2) (kapT ka 2) v) in V.
 split;[exact (res_affL _ _ _ _ _ (mZ_pos _) C (hres4_T ka K))|]. split.
 - change (lo4K ka<=lamT 2*v+kapT ka 2). unfold vL in V. nia.
 - change (0<=vL (lamT 2) (kapT ka 2) (scG (lamT 2) (kapT ka 2) v)).
   rewrite vL_scG. apply Z.mul_nonneg_nonneg;[pose proof (lamT_ge 2);lia|exact V].
Qed.
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi kapN lamNext phiG EXG vL lin3e34_tr.MRof.
Lemma tie_middle ka w xs b v :
 (3<=ka)%nat -> xs<>[] -> syncedAt ka xs (N.to_nat b) (update4 ka v) ->
 allows4 ka v ->
 joins (middle ka w) (highD ka) xs (b-2)%N=true.
Proof.
 intros K N (H & E) U.
 apply (joins_last _ _ _ _ _ N eq_refl).
 replace (Z.of_nat (N.to_nat b-2)) with (Z.of_N (b-2)) in H,E by lia.
 pose proof (proj1 (proj2 (proj2 (proj2 (sizes_ok ka 0 w K))))) as C.
 exact (joins_ok (middle ka w) (highD ka) _ _ _ (proj1 (proj2 C))
         (proj1 (proj2 (proj2 C))) H E (shift_first ka v K U)).
Qed.
Local Open Scope nat_scope.
Definition threeD ka w := twoD ka 3 w++[highD ka].
Theorem attach n irr k i t l R ts y xs b v a r c w :
 let ka:=level n in let p:=row4 a in let s:=freshL xs (N.to_nat b) in
 xs<>[] -> syncedAt ka xs (N.to_nat b) (update4 ka v) -> allows4 ka v -> pre4 ka p ->
 paired n irr k i t l (runsZ (front4 ka) (zone4 ka p) R) ts y r s c ->
 TowerBoth n irr k i t l R (threeD ka w) [freshL ts y;s;p] c.
Proof.
 intros ka p s X Sync Ok Pre (_ & _ & _ & _ & _ & (A & J & B & _) & Al & Rel).
 pose proof (tie_middle ka w xs b v ltac:(unfold ka,level;lia) X Sync Ok) as Test.
 split;[|exact (conj Al Rel)].
 split;[exact A|]. split;[exact J|]. split;[exact B|]. split.
 - unfold s,freshL in B |- *.
   replace (N.of_nat (N.to_nat b-2)) with (b-2)%N in B |- * by lia.
   exact (born_link (middle ka w) (highD ka) _ _ p
     (proj1 (proj2 (proj2 (sizes_ok ka 3 w ltac:(unfold ka,level;lia))))) B Test eq_refl).
 - exact (conj Pre (conj I I)).
Qed.
