(* lin3yb1_four (stage lin3yb1, by hand): ROW TWO'S MARKER 0 ONE DATE LATER, at S m, when the root is the low one of remainder 3 (C = 4m+15).
   lin3exv's identity at t = m+4 links it to the root's own price rootX k = value at (C, marker (C+1)/2), so rootX <= 15 X gives two cases and no gap: saved, or gone with the numbers a gone row needs (lin3exv_edge.spentMark).
   The line's masses are massR / 16336; before_dk is lin3exv_edge.before_small for any mass.  No level, no step bound. *)
From L3 Require lin3yb1_zero lin3yb1_own lin3yb1_root.
From L3 Require lin3yb1_date lin3yb1_rect lin3xt8_root lin3h68_root lin3w13_rootg lin3e669_origin lin3e259_index lin3e546_gate lin3i43_cut lin3h78_wide lin3h15_e504_hist lin3h17_e546_gate lin3e305_room lin3e565_tail lin3e547_product lin3e671_law.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product lin3e549_second lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3exv_edge.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lG := lin3yb1_date.lG.
Theorem before_dk k j d r W h : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> vL (lamT (S j)) (kapT k (S j)) r=W -> (2<=h)%nat ->
 valueAt d r h 0<=64*4^Z.of_nat (dP d) -> valueAt d r (h-1) 0<=4^Z.of_nat (dP d) /\ valueAt d r (h-1) 1<=4^Z.of_nat (dP d).
Proof.
 intros K D El Ek Ep B H V. pose proof (lin3i43_cut.mass_at d r h 0 D ltac:(lia)) as E0. pose proof (lin3i43_cut.mass_at d r (h-1) 0 D ltac:(lia)) as E1. pose proof (lin3i43_cut.mass_at d r (h-1) 1 D ltac:(lia)) as E2.
 rewrite El,Ek,B in E0,E1,E2. unfold vL in E0,E1,E2.
 pose proof (kap_small k (S j) K) as Kp. pose proof (below_small k j K) as Bs. unfold below in Bs.
 rewrite Ep in V|-*. pose proof (lam_big (S j)) as L. change (2^20) with 1048576 in L.
 rewrite gain_base in E0,E1. unfold gainAt in E2. replace (h-1-1)%nat with (h-2)%nat in E2 by lia. change (Z.of_nat 1) with 1 in E2. rewrite Z.pow_1_r in E2.
 replace (Z.of_nat h) with (Z.succ (Z.succ (Z.of_nat (h-2)))) in E0 by lia. replace (Z.of_nat (h-1)) with (Z.succ (Z.of_nat (h-2))) in E1 by lia.
 rewrite (Z.pow_succ_r _ (Z.succ (Z.of_nat (h-2)))) in E0 by lia. rewrite (Z.pow_succ_r _ (Z.of_nat (h-2))) in E0,E1 by lia. unfold muL in E2.
 assert (Kx:kapT k (S j)<=(lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))).
 { refine (Z.le_trans _ _ _ (proj2 Kp) _). apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite (size_S k (S j)).
   assert (1<=4^Z.of_nat (PL k (S j))) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=4^Z.of_nat (PL k (S j))) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by nia. nia. }
 assert (X0:0<4^Z.of_nat (PL k (S (S j)))) by (apply Z.pow_pos_nonneg;lia).
 revert V E0 E1 E2 Kx Kp L X0. generalize (valueAt d r h 0) (valueAt d r (h-1) 0) (valueAt d r (h-1) 1) (4^Z.of_nat (PL k (S (S j)))) (kapT k (S j)) (lamT (S j)) (lamT (S j)^Z.of_nat (h-2)) W.
 clear. intros v0 v1 v2 X kp l g M V E0 E1 E2 Kx (Kp & _) L X0.
 assert (A:l*(l*(g*M))<=(l-1)*(65*X)) by (replace (l*(l*(g*M))) with (l*(l*g)*M) by ring;rewrite <-E0;nia).
 assert (B:l*(g*M)<=65*X) by nia.
 assert (C:l*(4*(g*M))<=260*X) by lia.
 split.
 - assert (D:(l-1)*v1<=65*X) by (replace (l*g*M) with (l*(g*M)) in E1 by ring;lia). nia.
 - assert (D:(l-1)*v2<=4*(65*X)) by (replace ((4*l-3)*g*M) with (4*(l*(g*M))-3*(g*M)) in E2 by ring;assert (0<=g*M \/ g*M<0) by lia;nia). nia.
Qed.
(* the root's own price and row two's marker 0 one date later *)
Theorem root_four k m x' : (7<=k)%nat -> lin3yb1_own.rootC k=(4*m+15)%nat -> 16336*vL (lamT 1) (kapT k 1) x'=lG k 0 (S m) 0 -> linked k 0 (lin3yb1_root.rootX k) x'.
Proof.
 intros K EC E'. set (d:=lowD k 3). set (r:=@lin3h15_e504_hist.due true k 0%nat). set (t:=(m+4)%nat).
 assert (Ex:lin3yb1_root.rootX k=valueAt d r (4*t-1) (2*t)).
 { unfold lin3yb1_root.rootX. rewrite EC. replace (4*m+15)%nat with (4*t-1)%nat by (unfold t;lia).
   assert (Mk:lin3e259_index.markerAt 2 (4*t-1)=(2*t)%nat) by (unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;symmetry;apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);unfold t;lia).
   rewrite Mk. reflexivity. }
 rewrite Ex. set (x:=valueAt d r (4*t-1) (2*t)).
 pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k K))) as D.
 pose proof (mass_mark d r (4*t-1) (2*t) D ltac:(unfold t;lia)) as V. fold x in V.
 unfold d in V. rewrite !lin3w13_rootg.cap_row,lin3w13_rootg.lam_row in V.
 assert (V1:vL (lamT 0) (kapT k 0) x=gainAt (lamT 0) (4*t-1) (2*t)*lin3h68_root.startMassL true k).
 { change (lamT 0) with lam2. change (kapT k 0) with (kap2K k). unfold lin3h68_root.startMassL. rewrite !lin3w13_rootg.cap_form. exact V. }
 clear V. pose proof (lin3yb1_zero.mass_root k t ltac:(unfold t;lia)) as Ma. replace (t-3)%nat with (S m) in Ma by (unfold t;lia). rewrite <-E' in Ma.
 rewrite <-(lin3xt8_root.line_root_mass k ltac:(lia)) in Ma. split.
 - assert (N:0<=vL (lamT 0) (kapT k 0) x) by (rewrite V1;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (lin3h68_root.start_positive true k ltac:(lia)))]). unfold vL in N. exact N.
 - change (Z.sub (lamT 0) 1*x+kapT k 0) with (vL (lamT 0) (kapT k 0) x). change ((lamT 1-1)*x'+kapT k 1) with (vL (lamT 1) (kapT k 1) x'). rewrite V1.
   revert Ma. generalize (mm (lamT 0)^3) (Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))) (vL (lamT 1) (kapT k 1) x') (gainAt (lamT 0) (4*t-1) (2*t)) (lin3h68_root.startMassL true k). clear. intros a b c g s H.
   apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring.
Qed.
(* two cases and no gap *)
Theorem two_spent k m d r W : (7<=k)%nat -> lin3yb1_own.rootC k=(4*m+15)%nat -> LvD d -> dlam d=lamT 1 -> dkap d=kapT k 1 -> dP d=PL k 2 -> vL (lamT 1) (kapT k 1) r=W -> 16336*W=massR k 0 -> (1<=m)%nat ->
 lin3yb1_root.rootX k<=15*4^Z.of_nat (upperP k) -> valueAt d r (S m) 0<=AP (dP d) \/ spentMark d r (S m).
Proof.
 intros K EC D El Ek Ep B Em M1 C.
 assert (E':16336*vL (lamT 1) (kapT k 1) (valueAt d r (S m) 0)=lG k 0 (S m) 0).
 { pose proof (lin3i43_cut.mass_at d r (S m) 0 D ltac:(lia)) as V. rewrite El,Ek,B in V. rewrite V. unfold lin3yb1_date.lG. rewrite <-Em. ring. }
 pose proof (next_cap k 0 _ _ K (root_four k m _ K EC E') 15 ltac:(lia) C) as U.
 assert (X0:0<4^Z.of_nat (PL k 2)) by (apply Z.pow_pos_nonneg;lia).
 assert (V:valueAt d r (S m) 0<=64*4^Z.of_nat (dP d)) by (rewrite Ep;lia).
 destruct (before_dk k 0 d r W (S m) K D El Ek Ep B ltac:(lia) V) as (A & A'). rewrite <-Ep in X0.
 destruct (Z.le_gt_cases (valueAt d r (S m) 0) (AP (dP d))) as [S0|G];[left;exact S0|right]. unfold spentMark. lia.
Qed.
Lemma room_ap k j : (7<=k)%nat -> 11*4^Z.of_nat (PL k (S (S j)))<=2*AP (PL k (S (S j))).
Proof. intro K. rewrite (lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))). pose proof (size_pow _ (size_ge k j K)). lia. Qed.
