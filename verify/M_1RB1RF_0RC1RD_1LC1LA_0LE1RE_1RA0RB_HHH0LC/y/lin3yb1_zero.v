(* lin3yb1_zero (stage lin3yb1, by hand): MARKER 0 OF EVERY ROW OF THE LINE IS SAVED AT ITS LAST VISIT, with nothing assumed beyond the dates.
   lin3exv's identity (the next row's marker 0 is four times the value) is homogeneous in the masses, so it holds for the line's masses massR / 16336 as well.
   cap_row : row i's price under the ceiling at every date before u -> the next row's marker 0 at thirdLength u - 1 is at most 2 tops, hence at most AP.
   cap_root: the root limit at date 4m+11 (a premise of rowsGiven's consumers) -> the same for row two at m. *)
From L3 Require lin3yb1_date lin3yb1_rect lin3xt8_root lin3h68_root lin3w13_rootg lin3e669_origin lin3e259_index lin3e546_gate lin3i43_cut lin3h78_wide lin3h15_e504_hist lin3h17_e546_gate lin3e305_room lin3e565_tail lin3e547_product lin3e671_law.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product lin3e549_second lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3exv_edge.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lG := lin3yb1_date.lG.
Theorem mass_row k j t : (3<=t)%nat -> mm (lamT (S j))^3*lG k (S j) (t-3) 0=Sp (lamT (S j))*Gr (lamT (S j)) (4^Z.of_nat (PL k (S (S j))))*lG k j (4*t) (2*t).
Proof.
 intro T. unfold lin3yb1_date.lG. pose proof (lamT_ge (S j)) as L. rewrite gain_base,gain_even by lia. cbn [massR]. rewrite child_form,(lam_S (S j)).
 rewrite <-(power_split (mm (lamT (S j))) t T). ring.
Qed.
Theorem mass_root k t : (3<=t)%nat -> mm (lamT 0)^3*lG k 0 (t-3) 0=Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))*(gainAt (lamT 0) (4*t-1) (2*t)*startMass k).
Proof.
 intro T. unfold lin3yb1_date.lG. rewrite gain_base,(lam_S 0). pose proof (base_child k) as B. pose proof (gain_root (lamT 0) t ltac:(lia)) as G. rewrite <-(power_split (mm (lamT 0)) t T) in G.
 change (massR k 0) with (basePrice k). change (PL k 1) with (upperP k). refine (root_alg (lamT 0) _ _ _ _ _ _ _ _ B G). pose proof (lamT_ge 0) as L. intro Z0. rewrite Z0 in L. apply L. reflexivity.
Qed.
Lemma tops_ap k j : (7<=k)%nat -> 2*4^Z.of_nat (PL k (S (S j)))<=AP (PL k (S (S j))).
Proof. intro K. rewrite (lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))). pose proof (size_pow _ (size_ge k j K)). lia. Qed.
Lemma scaled a b g : 16336*a=g -> 16336*b=g -> a=b. Proof. lia. Qed.
Theorem cap_row k j t x x' : (7<=k)%nat -> (3<=t)%nat -> 16336*vL (lamT (S j)) (kapT k (S j)) x=lG k j (4*t) (2*t) -> 16336*vL (lamT (S (S j))) (kapT k (S (S j))) x'=lG k (S j) (t-3) 0 ->
 4*x<=4^Z.of_nat (PL k (S (S j))) -> x'<=AP (PL k (S (S (S j)))).
Proof.
 intros K T E E' H. pose proof (mass_row k j t T) as Ma. rewrite <-E,<-E' in Ma.
 assert (Lk:linked k (S j) x x').
 { split.
   - assert (N:0<=lG k j (4*t) (2*t)) by (unfold lin3yb1_date.lG;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia)))]). rewrite <-E in N. unfold vL in N. lia.
   - unfold vL in Ma. revert Ma. generalize (mm (lamT (S j))^3) (Sp (lamT (S j))*Gr (lamT (S j)) (4^Z.of_nat (PL k (S (S j))))) ((lamT (S (S j))-1)*x'+kapT k (S (S j))) ((lamT (S j)-1)*x+kapT k (S j)). clear. intros a b c d H.
     apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring. }
 exact (Z.le_trans _ _ _ (next_quarter k (S j) x x' K Lk H) (tops_ap k (S j) K)).
Qed.
(* the root's last call *)
Theorem cap_root k m x' : (7<=k)%nat -> @lin3h17_e546_gate.rootLimit true k (4*m+11) -> 16336*vL (lamT 1) (kapT k 1) x'=lG k 0 m 0 -> x'<=AP (PL k 2).
Proof.
 intros K Lim E'. set (d:=lowD k 3). set (r:=@lin3h15_e504_hist.due true k 0%nat). set (t:=(m+3)%nat). set (x:=valueAt d r (4*t-1) (2*t)).
 pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k K))) as D.
 pose proof (mass_mark d r (4*t-1) (2*t) D ltac:(unfold t;lia)) as V. fold x in V.
 unfold d in V. rewrite !lin3w13_rootg.cap_row,lin3w13_rootg.lam_row in V.
 assert (V1:vL (lamT 0) (kapT k 0) x=gainAt (lamT 0) (4*t-1) (2*t)*lin3h68_root.startMassL true k).
 { change (lamT 0) with lam2. change (kapT k 0) with (kap2K k). unfold lin3h68_root.startMassL. rewrite !lin3w13_rootg.cap_form. exact V. }
 clear V.
 pose proof (mass_root k t ltac:(unfold t;lia)) as Ma. replace (t-3)%nat with m in Ma by (unfold t;lia). rewrite <-E' in Ma.
 rewrite <-(lin3xt8_root.line_root_mass k ltac:(lia)) in Ma.
 assert (Lk:linked k 0 x x').
 { split.
   - assert (N:0<=vL (lamT 0) (kapT k 0) x) by (rewrite V1;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (lin3h68_root.start_positive true k ltac:(lia)))]). unfold vL in N. exact N.
   - change (Z.sub (lamT 0) 1*x+kapT k 0) with (vL (lamT 0) (kapT k 0) x). change ((lamT 1-1)*x'+kapT k 1) with (vL (lamT 1) (kapT k 1) x'). rewrite V1.
     revert Ma. generalize (mm (lamT 0)^3) (Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))) (vL (lamT 1) (kapT k 1) x') (gainAt (lamT 0) (4*t-1) (2*t)) (lin3h68_root.startMassL true k). clear. intros a b c g s H.
     apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring. }
 assert (H:4*x<=4^Z.of_nat (PL k 1)).
 { pose proof (proj1 (lin3h68_root.full_limitL true k (4*m+11)) Lim) as F. unfold increase in F. cbv zeta in F.
   assert (Mk:lin3e259_index.markerAt 2 (4*m+11)=(2*t)%nat) by (unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;symmetry;apply (Nat.div_unique (4*m+11+1) 2 (2*t) 0);unfold t;lia).
   rewrite Mk in F. replace (4*m+11)%nat with (4*t-1)%nat in F by (unfold t;lia).
   assert (F1:vL (lamT 0) (kapT k 0) x<=limitMass k) by (rewrite V1;exact F).
   rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form in F1. change (vL (lamT 0) (kapT k 0) x) with (vL lam2 (kap2K k) x) in F1. rewrite lin3w13_rootg.cap_form in F1. change (PL k 1) with (upperP k).
   pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D4.
   revert F1 D4. generalize x ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)). clear. intros. lia. }
 exact (Z.le_trans _ _ _ (next_quarter k 0 x x' K Lk H) (tops_ap k 0 K)).
Qed.
