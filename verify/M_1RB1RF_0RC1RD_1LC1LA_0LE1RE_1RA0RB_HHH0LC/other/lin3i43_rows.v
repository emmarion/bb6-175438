From L3 Require lin3e20_zone lin3e227_upper lin3e257_budget lin3e27_geo lin3e304_many lin3e305_room lin3e305_transfer lin3e309_factors lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e549_curve lin3e549_gate lin3e555_order lin3e570_row lin3e573_order lin3e579_class lin3e598_upper lin3e695_drop lin3e698_rate lin3e698_scale lin3e714_train lin3e716_iter lin3e735_plain lin3e83_law lin3e9_unit lin3f10_guard lin3f27_link lin3h36_four lin3h42_rect lin3h68_price lin3h68_root lin3h70_third lin3h75_stop lin3h87_two lin3i27_rect lin3i31_slack lin3i31_tower lin3i37_inst lin3i40_rows lin3i40_toll lin3i42_link lin3i43_cut lin3z07_third.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e549_gate lin3e40_l3 lin3e39_inst lin3e20_zone lin3e27_geo lin3e227_upper lin3e41_fin lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3h42_rect lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Opaque lin3h22_values.amountAt lin3e573_order.valueAt.
Lemma gain_drop l (u j:nat) : 1<=l -> (j+2<=u)%nat -> gainAt l u (j+2)<=16*gainAt l u j.
Proof.
 intros L J. unfold gainAt.
 replace (Z.of_nat (j+2)) with (Z.of_nat j+2) by lia.
 replace (Z.of_nat (u-j)) with (Z.of_nat (u-(j+2))+2) by lia.
 rewrite !Z.pow_add_r by lia.
 assert (A:0<=muL l^Z.of_nat j) by (apply Z.pow_nonneg;unfold muL;lia).
 assert (B:0<=l^Z.of_nat (u-(j+2))) by (apply Z.pow_nonneg;lia).
 assert (C:muL l^2<=16*l^2) by (unfold muL;nia).
 set (a:=muL l^Z.of_nat j) in *. set (b:=l^Z.of_nat (u-(j+2))) in *. set (m:=muL l^2) in *. set (q:=l^2) in *.
 clearbody a b m q.
 assert (D:a*m*b<=a*(16*q)*b).
 { apply Z.mul_le_mono_nonneg_r;[exact B|]. apply Z.mul_le_mono_nonneg_l;[exact A|exact C]. }
 lia.
Qed.
Theorem toll_twoG k g x : (7<=k)%nat -> 0<=x -> 4+pK k<=x+(554+2*Z.of_nat k) -> 0<=g ->
 2^x<=g -> 16*row_scale k 1<=g*BL k.
Proof.
 intros K X H G0 G.
 pose proof (proj1 (lin3e698_scale.second_band k ltac:(lia))) as B. unfold lin3e309_factors.base_power in B.
 assert (E:2^(568+2*Z.of_nat k)=2^(554+2*Z.of_nat k)*2^14).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite E,<-Z.mul_assoc in B.
 pose proof (lin3e305_transfer.scale_pos k 1) as SP.
 assert (S0:0<=2^14*row_scale k 1) by lia.
 pose proof (lin3e698_rate.above_rate _ _ (pK k) (554+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (lin3e549_curve.base_positive k ltac:(lia)))
   S0 ltac:(unfold pK;lia) ltac:(lia) X B G H) as A.
 rewrite (lin3h68_price.base_scale true k ltac:(lia)) in A.
 exact (lin3i40_toll.line_alg _ _ _ (row_scale k 1) G0 (lin3h68_price.base_positiveL true k ltac:(lia))
   (lin3h68_root.factor_range true) ltac:(lia) A).
Qed.
Theorem toll_threeG k g x : (7<=k)%nat -> 0<=x -> 4+pK k<=x+(2340+2*Z.of_nat k) -> 0<=g ->
 2^x<=g -> 16*row_scale k 2<=g*TBL k.
Proof.
 intros K X H G0 G.
 pose proof (lin3z07_third.third_base_low k ltac:(lia)) as B. unfold lin3e309_factors.base_power in B.
 assert (E:2^(2354+2*Z.of_nat k)=2^(2340+2*Z.of_nat k)*2^14).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite E,<-Z.mul_assoc in B.
 pose proof (lin3e305_transfer.scale_pos k 2) as SP.
 assert (S0:0<=2^14*row_scale k 2) by lia.
 pose proof (lin3e698_rate.above_rate _ _ (pK k) (2340+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (lin3e598_upper.third_positive k K))
   S0 ltac:(unfold pK;lia) ltac:(lia) X B G H) as A.
 rewrite (lin3h70_third.third_scaleL true k ltac:(lia)) in A.
 exact (lin3i40_toll.line_alg _ _ _ (row_scale k 2) G0 (lin3h70_third.third_positiveL true k K)
   (lin3h68_root.factor_range true) ltac:(lia) A).
Qed.
Lemma top_twoG k (U':nat) x v : (7<=k)%nat -> 0<=x -> 4+x+(587+2*Z.of_nat k)<=pK k -> lam3^Z.of_nat U'<=2^x ->
 0<=BL k -> vL lam3 (kap3K k) v=gainAt lam3 U' 0*BL k -> v<=lin3e40_l3.M3K k.
Proof.
 intros Hk X H G HW Mv. pose proof lin3h36_four.lam3_sixteen as L3.
 assert (Pt:lin3e549_gate.priceTest lam3 (lin3e304_many.threshold k 1) (lam3^Z.of_nat U'*BL k) 0).
 { apply (two_test k U' 0 x Hk (Nat.le_0_l _) X H). rewrite lin3i43_cut.gain_zero. exact G. }
 exact (lin3h75_stop.corner_top lam3 (kap3K k) (lin3e304_many.threshold k 1) 0 (BL k) v _ _ U' 0 (lin3e40_l3.M3K k) ltac:(lia)
   (lin3h87_two.top_threshold k) HW (Nat.le_0_l _) (Z.le_refl _) eq_refl Pt Mv).
Qed.
Lemma rOKn (mg:Z) : 1<=mg<=20 -> lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1).
Proof. unfold lin3f10_guard.rOK. lia. Qed.
Lemma dm3 k a b c : dM (d3K k a b c)=lin3e40_l3.M3K k.
Proof. reflexivity. Qed.
Lemma pl_mod k i : (PL k (S i) mod 4=0)%nat.
Proof.
 change ((Pnx (PL k i)) mod 4=0)%nat. unfold Pnx. generalize (PL k i). intro x.
 replace (4*x+8)%nat with ((x+2)*4)%nat by lia. apply Nat.Div0.mod_mul.
Qed.
Theorem coord_guard (k:nat) (d:ldat) (W:Z) (x:nat->Z) (U K i u m jT:nat) (V:Z) (mg:Z) (v:lin3e257_budget.fields)
 (fr:lin3f27_link.front) (lo hi:nat) :
 (7<=k)%nat -> (i<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (dh d<=40)%nat -> (100<=u)%nat ->
 tollL (dP d)<=rowPrice d (x 0%nat) u ->
 (u<=S U)%nat -> (u/2<=S K)%nat -> (u<m)%nat ->
 valueAt d (x 0%nat) (m-1) 0<=APz (dP d) ->
 (jT+2<=u/2)%nat -> vL (lamT i) (kapT k i) (x 0%nat)=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) u jT*V ->
 (2*(8*k+64+8*i)<=u)%nat -> 1<=mg<=20 ->
 botOKG (dP d) (FE,3%nat) v ->
 (Pnx (dP d)+39<=lo)%nat -> (hi+lin3f27_link.rowGrow d (x 0%nat) u m+3<=lin3e714_train.limit (dP d))%nat ->
 rowGuardG mg d (x 0%nat) u m v (fr,3%nat) lo hi /\
 (0<savedCount d (x 0%nat) u (u/2) (m-u))%nat.
Proof.
 intros Hk HI El Ek Ep R Ra Lu Co Dh U100 Tl HU HK UM Pos J2 EV G Ub Mg Bg Lo Hi.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply pl_mod).
 assert (Rs:forall y,(dlam d*y+dkap d) mod 4=3) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (Tw:tollL (dP d)<=valueAt d (x 0%nat) u jT).
 { destruct R as (D & _). apply (lin3i43_cut.toll_at d (x 0%nat) u jT V D).
   - rewrite Ep. exact (lin3e38_lvl.regPL k (S i) ltac:(lia)).
   - rewrite El. exact (lin3e40_w4.lamT_ge i).
   - rewrite El,Ek,Ep. exact (lin3i40_toll.kap_const k i ltac:(lia)).
   - pose proof (Nat.Div0.div_le_upper_bound u 2 u ltac:(lia)). lia.
   - rewrite El,Ek. exact EV.
   - rewrite El,Ep. exact G. }
 destruct (rOKn mg Mg) as (R0 & R1).
 exact (lin3i43_cut.rect_guard d W x U K i u m jT k mg v fr lo hi R Ra El Lu Co (lin3i37_inst.age_big d i u Dh U100)
   P4 Rs Tl ltac:(lia) HU HK UM Pos (conj J2 Tw) Hk HI Ep Ek Ub R0 R1 Bg Lo Hi).
Qed.
Lemma coord2 k a b c : dlam (d3K k a b c)=lamT 1 /\ dkap (d3K k a b c)=kapT k 1 /\ dP (d3K k a b c)=PL k 2.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma coord3 k w : dlam (e4 k w)=lamT 2 /\ dkap (e4 k w)=kapT k 2 /\ dP (e4 k w)=PL k 3.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma coordT k j : dlam (rowG k j)=lamT (S (S (S j))) /\ dkap (rowG k j)=kapT k (S (S (S j))) /\ dP (rowG k j)=PL k (S (S (S (S j)))).
Proof.
 split;[exact (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j)|].
 split;[exact (lin3i40_toll.rowG_kap k j)|exact (row_size k j)].
Qed.
Lemma gain_nn l (u j:nat) : 0<=l -> 0<=muL l -> 0<=gainAt l u j.
Proof. intros L M. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;assumption. Qed.
Lemma drop_low l (u j h:nat) Y Y' : 1<=l -> (j+2=h)%nat -> (h<=u)%nat -> 0<=Y -> Y'=Y+4 -> 2^Y'<=gainAt l u h -> 2^Y<=gainAt l u j.
Proof.
 intros L E J Y0 EY H. subst h Y'. rewrite Z.pow_add_r in H by lia. change (2^4) with 16 in H.
 pose proof (gain_drop l u j L J) as D. revert H D. generalize (2^Y),(gainAt l u (j+2)),(gainAt l u j). intros;lia.
Qed.
Lemma coordS0 k : dlam (dscG k 0)=lamT 2 /\ dkap (dscG k 0)=kapT k 2 /\ dP (dscG k 0)=PL k 3.
Proof. exact (coord3 k 0). Qed.
Lemma coordSS k j : dlam (dscG k (S j))=lamT (S (S (S j))) /\ dkap (dscG k (S j))=kapT k (S (S (S j))) /\
 dP (dscG k (S j))=PL k (S (S (S (S j)))).
Proof. exact (coordT k j). Qed.
