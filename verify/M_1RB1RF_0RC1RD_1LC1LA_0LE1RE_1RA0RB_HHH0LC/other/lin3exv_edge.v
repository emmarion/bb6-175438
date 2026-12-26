From L3 Require lin3f68_mark lin3xf5_mark lin3x92_cap lin3e35_kap lin3e42_fast lin3e305_room lin3h78_wide lin3i43_cut lin3w13_rootg lin3w11_mass lin3w07_sharp lin3e669_origin lin3e671_law lin3e668_law lin3e565_tail lin3e546_gate lin3e548_cut lin3e259_index lin3x05_guard lin3e659_bound lin3e570_row lin3e318_ratio lin3exv_law lin3exv_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exv_edge (worker FOUR).  WHAT THE IDENTITY GIVES, level k and row variables.
   linked k i x x': the exact identity between a value x at scale 4^PL k (S i) (i = 0: the root row; i = j+1: row j+2) and the value x' of the next row's marker 0. *)
Local Notation Xk k i := (4^Z.of_nat (PL k (S i))).
Definition linked k i x x' : Prop :=
 0<=(lamT i-1)*x+kapT k i /\ mm (lamT i)^3*((lamT (S i)-1)*x'+kapT k (S i))=Sp (lamT i)*Gr (lamT i) (Xk k i)*((lamT i-1)*x+kapT k i).
Definition below k i : Z := 65*4^Z.of_nat (PL k i).
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt,muL. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia. Qed.
Theorem row_linked k j d r d' r' t : (7<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (3<=t)%nat ->
 linked k (S j) (valueAt d r (4*t) (2*t)) (valueAt d' r' (t-3) 0).
Proof.
 intros K R R' T. split.
 - rewrite (row_mass_at k j d r (4*t)%nat (2*t)%nat R ltac:(lia)). apply Z.mul_nonneg_nonneg;[apply gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia)))].
 - pose proof (four_exact k j d r d' r' t K R R' T) as H. cbv zeta in H. rewrite (proj1 (proj2 (proj2 (proj2 R)))) in H. exact H.
Qed.
Theorem root_linked k d' r' t : (7<=k)%nat -> isRow k 0 d' r' -> (3<=t)%nat ->
 linked k 0 (valueAt (lowD k 3) (due k 0) (4*t-1) (2*t)) (valueAt d' r' (t-3) 0).
Proof.
 intros K R' T. split.
 - rewrite (root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)). apply Z.mul_nonneg_nonneg;[apply gain_nn,lamT_ge|]. unfold startMass.
   pose proof (lin3w13_rootg.due_nn k K). pose proof (lin3w13_rootg.kap_nn k K). unfold vL. change lam2 with 68317413376. lia.
 - exact (root_four_exact k d' r' t K R' T).
Qed.
Section Bounds.
Variables (k i:nat) (x x':Z).
Hypothesis K : (7<=k)%nat.
Hypothesis Lk : linked k i x x'.
Local Notation X := (Xk k i).
Local Notation E := (below k i).
Local Notation m := (mm (lamT i)).
Lemma sides : m<=X /\ (0<=kapT k i<=(lamT i-1)*E) /\ (0<=kapT k (S i)<=(m*m-1)*(65*X)) /\ m^3*((m*m-1)*x'+kapT k (S i))=Sp (lamT i)*Gr (lamT i) X*((lamT i-1)*x+kapT k i).
Proof.
 split;[|split;[exact (kap_small k i K)|split]].
 - refine (Z.le_trans _ _ _ (mm_small k i K) _). rewrite size_S. assert (1<=4^Z.of_nat (PL k i)) by (apply (Z.pow_le_mono_r 4 0);lia).
   set (y:=4^Z.of_nat (PL k i)) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia.
 - rewrite <-lam_S. exact (kap_small k (S i) K).
 - rewrite <-lam_S. exact (proj2 Lk).
Qed.
Lemma below_nn : 0<=E.
Proof. unfold below. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]. Qed.
Lemma below_small : 1000000*E<=X.
Proof.
 unfold below. rewrite size_S. assert (A:4^976<=4^Z.of_nat (PL k i)) by (apply Z.pow_le_mono_r;[lia|pose proof (proj1 (regPL k i ltac:(lia)));lia]).
 assert (1000000<=4^976) by (vm_compute;discriminate). set (y:=4^Z.of_nat (PL k i)) in *. assert (B:1000000<=y) by lia. clearbody y. clear A.
 replace (y^4) with (y*(y*(y*y))) by ring. assert (1000000<=y*(y*y)) by nia. nia.
Qed.
(* THE IDENTITY WITH ITS ERROR: x' is 4 (X'/X) x, X' = 65536 X^4, up to a factor between 1-2/m and 1 and the two offsets *)
Theorem four_between : (m-2)*(262144*X^3)*x<=m*(x'+65*X) /\ x'<=262144*X^3*(x+E).
Proof.
 destruct sides as (A & B & C & D). pose proof (lam_big i) as L. split.
 - exact (four_least _ _ _ _ _ _ _ _ L A B C (proj1 Lk) D).
 - exact (four_most _ _ _ _ _ _ _ _ L A B C (proj1 Lk) D below_nn).
Qed.
(* it is NOT exactly four: strictly below *)
Theorem not_four : 0<x -> m*E<=x -> x'<262144*X^3*x.
Proof. intros X0 H. destruct sides as (A & B & C & D). exact (below_four _ _ _ _ _ _ _ _ (lam_big i) A B C (proj1 Lk) D below_nn X0 H). Qed.
Lemma ap_next : AP (PL k (S (S i)))=8*(65536*X^4)-(3*Z.of_nat (PL k (S (S i)))+12) /\ 3*Z.of_nat (PL k (S (S i)))+12<=262144*X^3.
Proof.
 split.
 - rewrite (lin3h78_wide.ap_form _ (regPL k (S (S i)) ltac:(lia))),(size_S k (S i)). ring.
 - pose proof (lin3e305_room.wide_size _ (regPL k (S i) ltac:(lia))) as W. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx.
   assert (1<=X) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=X) in *. clearbody y. replace (y^3) with (y*(y*y)) by ring. assert (1<=y*y) by nia. nia.
Qed.
Theorem edge_saved : x+E<2*X -> x'<=AP (PL k (S (S i))).
Proof.
 intro H. destruct sides as (A & B & C & D). destruct ap_next as (Ea & Es). rewrite Ea.
 exact (saved_two _ _ _ _ _ _ _ _ (lam_big i) A B C (proj1 Lk) D _ below_nn Es H).
Qed.
Theorem edge_gone : 2*m*X<(m-2)*x -> AP (PL k (S (S i)))<x'.
Proof.
 intro H. destruct sides as (A & B & C & D). destruct ap_next as (Ea & Es). rewrite Ea.
 pose proof (gone_two _ _ _ _ _ _ _ _ (lam_big i) A B C (proj1 Lk) D ltac:(lia) H). lia.
Qed.
Theorem next_cap c : 0<=c -> x<=c*X -> 1000000*x'<=(4000000*c+4)*4^Z.of_nat (PL k (S (S i))).
Proof.
 intros C0 H. destruct four_between as (_ & U). pose proof below_small as S0. rewrite (size_S k (S i)).
 assert (Y:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg,Z.pow_nonneg;lia]).
 replace ((4000000*c+4)*(65536*X^4)) with (262144*X^3*(1000000*(c*X)+X)) by ring.
 apply Z.le_trans with (262144*X^3*(1000000*(x+E)));[lia|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem next_half c : 0<=c -> 2*x<=c*X -> 1000000*x'<=(2000000*c+4)*4^Z.of_nat (PL k (S (S i))).
Proof.
 intros C0 H. destruct four_between as (_ & U). pose proof below_small as S0. rewrite (size_S k (S i)).
 assert (Y:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg,Z.pow_nonneg;lia]).
 replace ((2000000*c+4)*(65536*X^4)) with (262144*X^3*(500000*(c*X)+X)) by ring.
 apply Z.le_trans with (262144*X^3*(1000000*(x+E)));[lia|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem next_quarter : 4*x<=X -> x'<=2*4^Z.of_nat (PL k (S (S i))).
Proof.
 intros H. destruct four_between as (_ & U). pose proof below_small as S0. pose proof below_nn as S1. rewrite (size_S k (S i)).
 assert (Y:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg,Z.pow_nonneg;lia]).
 assert (A:262144*X^3*(4*(x+E))<=262144*X^3*(2*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (65536*X^4) with (65536*X^3*X) by ring. lia.
Qed.
End Bounds.
(* ONE DATE EARLIER everything at markers 0 and 1 is small, whatever the value at the date (up to 64 X) *)
Theorem before_small k j d r h : (7<=k)%nat -> isRow k j d r -> (2<=h)%nat -> valueAt d r h 0<=64*4^Z.of_nat (dP d) ->
 valueAt d r (h-1) 0<=4^Z.of_nat (dP d) /\ valueAt d r (h-1) 1<=4^Z.of_nat (dP d).
Proof.
 intros K R H V. pose proof (row_mass_at k j d r h 0 R ltac:(lia)) as E0. pose proof (row_mass_at k j d r (h-1) 0 R ltac:(lia)) as E1. pose proof (row_mass_at k j d r (h-1) 1 R ltac:(lia)) as E2.
 pose proof (kap_small k (S j) K) as Kp. pose proof (below_small k j K) as Bs. unfold below in Bs.
 destruct R as (_ & _ & _ & Ep & _). rewrite Ep in V|-*. pose proof (lam_big (S j)) as L. change (2^20) with 1048576 in L.
 rewrite gain_base in E0,E1. unfold gainAt in E2. replace (h-1-1)%nat with (h-2)%nat in E2 by lia. change (Z.of_nat 1) with 1 in E2. rewrite Z.pow_1_r in E2.
 replace (Z.of_nat h) with (Z.succ (Z.succ (Z.of_nat (h-2)))) in E0 by lia. replace (Z.of_nat (h-1)) with (Z.succ (Z.of_nat (h-2))) in E1 by lia.
 rewrite (Z.pow_succ_r _ (Z.succ (Z.of_nat (h-2)))) in E0 by lia. rewrite (Z.pow_succ_r _ (Z.of_nat (h-2))) in E0,E1 by lia. unfold muL in E2.
 assert (Kx:kapT k (S j)<=(lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))).
 { refine (Z.le_trans _ _ _ (proj2 Kp) _). apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite (size_S k (S j)).
   assert (1<=4^Z.of_nat (PL k (S j))) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=4^Z.of_nat (PL k (S j))) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia. }
 assert (X0:0<4^Z.of_nat (PL k (S (S j)))) by (apply Z.pow_pos_nonneg;lia).
 revert V E0 E1 E2 Kx Kp L X0. generalize (valueAt d r h 0) (valueAt d r (h-1) 0) (valueAt d r (h-1) 1) (4^Z.of_nat (PL k (S (S j)))) (kapT k (S j)) (lamT (S j)) (lamT (S j)^Z.of_nat (h-2)) (massR k j).
 clear. intros v0 v1 v2 X kp l g M V E0 E1 E2 Kx (Kp & _) L X0.
 assert (A:l*(l*(g*M))<=(l-1)*(65*X)) by (replace (l*(l*(g*M))) with (l*(l*g)*M) by ring;rewrite <-E0;nia).
 assert (B:l*(g*M)<=65*X) by nia.
 assert (C:l*(4*(g*M))<=260*X) by lia.
 split.
 - assert (D:(l-1)*v1<=65*X) by (replace (l*g*M) with (l*(g*M)) in E1 by ring;lia). nia.
 - assert (D:(l-1)*v2<=4*(65*X)) by (replace ((4*l-3)*g*M) with (4*(l*(g*M))-3*(g*M)) in E2 by ring;assert (0<=g*M \/ g*M<0) by lia;nia). nia.
Qed.
(* THE EXTRA VISIT HAS TWO CASES AND NO GAP: marker 0 saved, or gone with everything a gone row needs *)
Definition spentMark d r h : Prop :=
 AP (dP d)<valueAt d r h 0 /\ valueAt d r h 0<=64*4^Z.of_nat (dP d) /\ 2*valueAt d r (h-1) 0<=11*4^Z.of_nat (dP d) /\ 2*valueAt d r (h-1) 1<=11*4^Z.of_nat (dP d).
Theorem extra_total k i x d r h : (7<=k)%nat -> isRow k i d r -> (2<=h)%nat -> linked k i x (valueAt d r h 0) -> x<=15*4^Z.of_nat (PL k (S i)) ->
 valueAt d r h 0<=AP (dP d) \/ spentMark d r h.
Proof.
 intros K R H Lk C. pose proof (next_cap k i x _ K Lk 15 ltac:(lia) C) as U. pose proof (proj1 (proj2 (proj2 (proj2 R)))) as Ep.
 assert (X0:0<4^Z.of_nat (PL k (S (S i)))) by (apply Z.pow_pos_nonneg;lia).
 assert (V:valueAt d r h 0<=64*4^Z.of_nat (dP d)) by (rewrite Ep;lia).
 destruct (before_small k i d r h K R H V) as (A & B). rewrite <-Ep in X0.
 destruct (Z.le_gt_cases (valueAt d r h 0) (AP (dP d))) as [S0|G];[left;exact S0|right]. unfold spentMark. lia.
Qed.
