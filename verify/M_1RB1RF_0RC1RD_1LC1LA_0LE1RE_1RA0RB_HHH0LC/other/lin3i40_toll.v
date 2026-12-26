From L3 Require lin3e20_zone lin3e221_loop lin3e227_upper lin3e27_geo lin3e302_pure lin3e305_room lin3e305_transfer lin3e309_factors lin3e311_factor lin3e311_kappa lin3e38_lvl lin3e38_sz lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e549_curve lin3e550_scale lin3e555_order lin3e570_ready lin3e570_row lin3e598_upper lin3e698_rate lin3e698_scale lin3e698_toll lin3e83_law lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h42_four lin3h42_rect lin3h68_price lin3h68_root lin3h70_third lin3h77_price lin3h77_rows lin3i27_grow lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3z07_third.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e20_zone lin3e302_pure lin3e27_geo lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3e38_sz lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3h42_rect lin3h42_four lin3i27_grow lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Lemma kap_const k i : (6<=k)%nat -> kapT k i<=row_scale k i.
Proof.
 intro K. induction i as [|i IH];[exact (lin3e550_scale.root_constant k K)|].
 exact (lin3e311_kappa.next_constant k i ltac:(lia) IH).
Qed.
Lemma line_alg (g f V R:Z) : 0<=g -> 0<V -> 1<=f<=16336 -> 0<=R -> 16*(2^14*R)<=g*(f*V) -> 16*R<=g*V.
Proof.
 intros G V0 F R0 H. change (2^14) with 16384 in H.
 assert (A:0<=g*V) by (apply Z.mul_nonneg_nonneg;lia).
 replace (g*(f*V)) with (f*(g*V)) in H by ring. nia.
Qed.
Theorem toll_two k (u:nat) x : (7<=k)%nat -> 0<=x -> 4+pK k<=x+(554+2*Z.of_nat k) ->
 2^x<=gainAt lam3 u (u/2) -> 16*row_scale k 1<=gainAt lam3 u (u/2)*BL k.
Proof.
 intros K X H G.
 pose proof (proj1 (lin3e698_scale.second_band k ltac:(lia))) as B. unfold lin3e309_factors.base_power in B.
 assert (E:2^(568+2*Z.of_nat k)=2^(554+2*Z.of_nat k)*2^14).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite E,<-Z.mul_assoc in B.
 pose proof (lin3e305_transfer.scale_pos k 1) as SP.
 assert (S0:0<=2^14*row_scale k 1) by lia.
 pose proof (lin3e698_rate.above_rate _ _ (pK k) (554+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (lin3e549_curve.base_positive k ltac:(lia)))
   S0 ltac:(unfold pK;lia) ltac:(lia) X B G H) as A.
 rewrite (lin3h68_price.base_scale true k ltac:(lia)) in A.
 pose proof lin3h36_four.lam3_sixteen as L3.
 exact (line_alg _ _ _ (row_scale k 1) (gain_nn lam3 u (u/2) ltac:(lia)) (lin3h68_price.base_positiveL true k ltac:(lia))
   (lin3h68_root.factor_range true) ltac:(lia) A).
Qed.
Theorem toll_three k (u:nat) x : (7<=k)%nat -> 0<=x -> 4+pK k<=x+(2340+2*Z.of_nat k) ->
 2^x<=gainAt (lamT 2) u (u/2) -> 16*row_scale k 2<=gainAt (lamT 2) u (u/2)*TBL k.
Proof.
 intros K X H G.
 pose proof (lin3z07_third.third_base_low k ltac:(lia)) as B. unfold lin3e309_factors.base_power in B.
 assert (E:2^(2354+2*Z.of_nat k)=2^(2340+2*Z.of_nat k)*2^14).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite E,<-Z.mul_assoc in B.
 pose proof (lin3e305_transfer.scale_pos k 2) as SP.
 assert (S0:0<=2^14*row_scale k 2) by lia.
 pose proof (lin3e698_rate.above_rate _ _ (pK k) (2340+2*Z.of_nat k) _ _ (Z.lt_le_incl _ _ (lin3e598_upper.third_positive k K))
   S0 ltac:(unfold pK;lia) ltac:(lia) X B G H) as A.
 rewrite (lin3h70_third.third_scaleL true k ltac:(lia)) in A.
 pose proof lin3h42_four.lam4_sixteen as L4.
 exact (line_alg _ _ _ (row_scale k 2) (gain_nn (lamT 2) u (u/2) ltac:(lia)) (lin3h70_third.third_positiveL true k K)
   (lin3h68_root.factor_range true) ltac:(lia) A).
Qed.
Lemma up_alg (l L m X W G g F:Z) : 2<=l -> 0<=L -> 0<=m -> 0<=X -> 0<=W -> 0<=g ->
 2^20*X^3*l^3*L^2<=F -> 16*(l*X)<=G*W -> G<=16*g*l^7*L*m ->
 16*(L*(65536*X^4))<=g*(F*(m*l^3*W)).
Proof.
 intros Hl HL Hm HX HW Hg HF H1 H2.
 set (t:=g*(l^6*(L*(m*W)))).
 assert (P6:0<=l^6) by (apply Z.pow_nonneg;lia).
 assert (P3:0<=l^3) by (apply Z.pow_nonneg;lia).
 assert (T0:0<=t) by (unfold t;repeat apply Z.mul_nonneg_nonneg;lia).
 assert (A:X<=t).
 { assert (B:G*W<=16*g*l^7*L*m*W) by (apply Z.mul_le_mono_nonneg_r;lia).
   replace (16*g*l^7*L*m*W) with (16*(l*t)) in B by (unfold t;ring).
   assert (C:l*X<=l*t) by lia. apply (proj2 (Z.mul_le_mono_pos_l X t l ltac:(lia))). exact C. }
 assert (M0:0<=m*l^3*W) by (repeat apply Z.mul_nonneg_nonneg;lia).
 assert (B:g*(2^20*X^3*l^3*L^2*(m*l^3*W))<=g*(F*(m*l^3*W))).
 { apply Z.mul_le_mono_nonneg_l;[exact Hg|]. apply Z.mul_le_mono_nonneg_r;[exact M0|exact HF]. }
 replace (g*(2^20*X^3*l^3*L^2*(m*l^3*W))) with (2^20*X^3*L*t) in B by (unfold t;ring).
 refine (Z.le_trans _ _ _ _ B).
 assert (X3:0<=X^3) by (apply Z.pow_nonneg;lia).
 assert (C:2^20*X^3*L*X<=2^20*X^3*L*t).
 { apply Z.mul_le_mono_nonneg_l;[|exact A]. repeat apply Z.mul_nonneg_nonneg;lia. }
 refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) C). change (2^20) with 1048576. ring.
Qed.
Lemma rel_alg (G g l L m:Z) X Y a : 0<=Y -> 0<=a -> G<=2^X -> 2^Y<=g -> 2^a<=l -> 2^(4*a)<=L -> l<=m ->
 X<=4+Y+12*a -> G<=16*g*l^7*L*m.
Proof.
 intros HY Ha HG Hg Hl HL Hm HX.
 pose proof (Z.pow_pos_nonneg 2 a ltac:(lia) Ha) as Pa.
 pose proof (Z.pow_pos_nonneg 2 Y ltac:(lia) HY) as PY.
 pose proof (Z.pow_pos_nonneg 2 (4*a) ltac:(lia) ltac:(lia)) as P4.
 assert (A7:(2^a)^7<=l^7) by (apply Z.pow_le_mono_l;lia).
 assert (P7:0<(2^a)^7) by (apply Z.pow_pos_nonneg;lia).
 apply (Z.le_trans _ _ _ HG). apply (Z.le_trans _ (2^(4+Y+12*a)));[apply Z.pow_le_mono_r;lia|].
 replace (4+Y+12*a) with (4+Y+a*7+4*a+a) by ring. rewrite !Z.pow_add_r,Z.pow_mul_r by lia. change (2^4) with 16.
 repeat (apply Z.mul_le_mono_nonneg;try lia).
 all:repeat apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma row_toll d r (u:nat) V : RegSz (dP d) -> 2<=dlam d -> dkap d<=dlam d*4^Z.of_nat (dP d) ->
 vL (dlam d) (dkap d) r=V -> 16*(dlam d*4^Z.of_nat (dP d))<=gainAt (dlam d) u (u/2)*V ->
 tollL (dP d)<=rowPrice d r u.
Proof. intros R L A E H. unfold rowPrice. exact (lin3e698_toll.full_test _ _ _ _ _ _ R L A E H). Qed.
Lemma cf41 l : cfL l 4 1=muL l*l^3.
Proof. unfold cfL. change (Z.of_nat 1) with 1. change (Z.of_nat (4-1)) with 3. rewrite Z.pow_1_r. reflexivity. Qed.
Lemma step_toll P l W G g : 2<=l -> 0<=W -> 0<=g -> 16*(l*4^Z.of_nat P)<=G*W -> G<=16*g*l^7*lamNext l*muL l ->
 16*(lamNext l*4^Z.of_nat (Pnx P))<=g*(factor P l*(cfL l 4 1*W)).
Proof.
 intros L W0 G0 H1 H2. rewrite lin3h77_price.pnx_pow,cf41.
 pose proof (lin3e27_geo.lamNext_ge l L) as LN.
 apply (up_alg l (lamNext l) (muL l) (4^Z.of_nat P) W G g (factor P l) L ltac:(lia) ltac:(unfold muL;lia)
   ltac:(apply Z.pow_nonneg;lia) W0 G0 (lin3e311_factor.factor_floor P l L) H1 H2).
Qed.
Lemma base_mass d W (x:nat->Z) U K : rowRect d W x U K -> vL (dlam d) (dkap d) (x 0%nat)=W.
Proof.
 intros (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
 unfold lin3h32_line.massG in M. rewrite M. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
Qed.
Lemma d3_lam k a b c : dlam (d3K k a b c)=lam3.
Proof. cbn [dlam d3K]. rewrite <-lam3_T. reflexivity. Qed.
Lemma d3_kap k a b c : dkap (d3K k a b c)=kap3K k.
Proof. cbn [dkap d3K]. rewrite <-(kap3K_T k). reflexivity. Qed.
Lemma rowG_kap k j : dkap (rowG k j)=kapT k (S (S (S j))).
Proof. destruct j;reflexivity. Qed.
Lemma tollrow2 k a b c r (u:nat) : (7<=k)%nat -> vL lam3 (kap3K k) r=BL k ->
 16*row_scale k 1<=gainAt lam3 u (u/2)*BL k -> tollL (dP (d3K k a b c))<=rowPrice (d3K k a b c) r u.
Proof.
 intros K E H. pose proof lin3h36_four.lam3_sixteen as L3.
 apply (row_toll (d3K k a b c) r u (BL k)).
 - exact (lin3e38_lvl.regPL k 2 ltac:(lia)).
 - rewrite d3_lam. lia.
 - rewrite d3_lam,d3_kap. pose proof (kap_const k 1 ltac:(lia)) as C. unfold lin3e305_room.row_scale in C.
   rewrite <-lam3_T,<-(kap3K_T k) in C. exact C.
 - rewrite d3_lam,d3_kap. exact E.
 - rewrite d3_lam. unfold lin3e305_room.row_scale in H. rewrite <-lam3_T in H. exact H.
Qed.
Lemma tollrow3 k w r (u:nat) : (7<=k)%nat -> vL (lamT 2) (kapT k 2) r=TBL k ->
 16*row_scale k 2<=gainAt (lamT 2) u (u/2)*TBL k -> tollL (dP (e4 k w))<=rowPrice (e4 k w) r u.
Proof.
 intros K E H. pose proof lin3h42_four.lam4_sixteen as L4.
 apply (row_toll (e4 k w) r u (TBL k)).
 - exact (lin3e38_lvl.regPL k 3 ltac:(lia)).
 - rewrite (lin3h77_rows.el4 k w). lia.
 - rewrite (lin3h77_rows.el4 k w),(lin3h77_rows.ek4 k w). exact (kap_const k 2 ltac:(lia)).
 - rewrite (lin3h77_rows.el4 k w),(lin3h77_rows.ek4 k w). exact E.
 - rewrite (lin3h77_rows.el4 k w). exact H.
Qed.
Lemma tollrowT k j r (u:nat) V : (7<=k)%nat -> vL (dlam (rowG k j)) (dkap (rowG k j)) r=V ->
 16*(lamT (S (S (S j)))*4^Z.of_nat (PL k (S (S (S (S j))))))<=gainAt (lamT (S (S (S j)))) u (u/2)*V ->
 tollL (dP (rowG k j))<=rowPrice (rowG k j) r u.
Proof.
 intros K E H. pose proof (lin3e40_w4.lamT_ge (S (S (S j)))) as L.
 apply (row_toll (rowG k j) r u V).
 - rewrite row_size. exact (lin3e38_lvl.regPL k _ ltac:(lia)).
 - rewrite row_lam. exact L.
 - rewrite row_lam,rowG_kap,row_size. exact (kap_const k (S (S (S j))) ltac:(lia)).
 - exact E.
 - rewrite row_lam,row_size. exact H.
Qed.
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Lemma bound_four k G g : (7<=k)%nat -> 0<=g -> 16*row_scale k 2<=G*TBL k ->
 G<=16*g*lamT 2^7*lamT 3*muL (lamT 2) -> 16*(lamT 3*4^Z.of_nat (PL k 4))<=g*W5 k.
Proof.
 intros K G0 H1 H2. pose proof lin3h42_four.lam4_sixteen as L4.
 rewrite unit_three. rewrite (lin3e41_fin.lamT_S 2) in H2 |- *.
 exact (step_toll (PL k 3) (lamT 2) (TBL k) G g ltac:(lia) (Z.lt_le_incl _ _ (lin3h70_third.third_positiveL true k K)) G0 H1 H2).
Qed.
Local Opaque lin3h22_values.amountAt.
Lemma rect_lowW n a b c (Uf Kf:nat->nat) i :
 priceInv (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   (W5 (level n)) (childClock (e4 (level n) 0) (childClock (d3K (level n) 17 17 0) (am (level n) 0) 0%nat)) Uf Kf (fun _=>1) i ->
 rowRect (dscG (level n) (S i))
  (WT (level n) 2 lin3e40_x.ucf3A (level n+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 (level n)) i)
  (childClock (lin3i27_grow.lowD (d3K (level n) a b c) (dscG (level n)) (S i)) (lin3i27_grow.lowR n (d3K (level n) a b c) (dscG (level n)) (S i)))
  (Uf i) (Kf i).
Proof. intros (R & _). rewrite (clock_eq n a b c i) in R. exact R. Qed.
Lemma half_of u n : (u=2*n \/ u=2*n+1)%nat -> (u/2=n)%nat.
Proof. intros [E|E];subst u;symmetry;[apply (Nat.div_unique _ 2 n 0)|apply (Nat.div_unique _ 2 n 1)];lia. Qed.
Lemma mu_ge l : 2<=l -> l<=muL l.
Proof. unfold muL. lia. Qed.
