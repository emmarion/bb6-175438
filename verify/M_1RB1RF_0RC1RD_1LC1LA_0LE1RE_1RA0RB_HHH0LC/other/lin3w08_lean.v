From L3 Require lin3e221_loop lin3e27_geo lin3e305_room lin3e309_factors lin3e38_lvl lin3e38_sz lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e523_paid lin3e524_update lin3e530_ledger lin3e549_second lin3e555_order lin3e570_row lin3h22_values lin3h36_four lin3h68_price lin3h87_block lin3i37_row lin3i40_rows lin3i40_toll lin3w07_sharp lin3w08_pow lin3w08_rows lin3w08_turn lin3w09_rect.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e40_l3 lin3e39_inst lin3e530_ledger lin3e27_geo lin3h22_values lin3e41_fin lin3e38_lvl lin3e38_sz.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation base_power := lin3e309_factors.base_power.
Local Notation KLO2 := lin3h87_block.KLO2.
Local Notation KHI2 := lin3h87_block.KHI2.
Local Notation unit2 := lin3h87_block.unit2.
Local Notation M3K := lin3e40_l3.M3K.
Local Opaque lin3h22_values.amountAt lamT Z.pow.
Lemma row_mass l a r u : 2<=l -> vL l a (lin3e530_ledger.passAt l a r u (u/2))=gainAt l u (u/2)*vL l a r.
Proof.
 intro L.
 unfold lin3e530_ledger.passAt,lin3e530_ledger.passAt,lin3e530_ledger.inputAt,gainAt.
 pose proof (Nat.Div0.mul_div_le u 2) as H. assert (J:(u/2<=u)%nat) by (clear - H;lia). clear H. revert J. generalize (u/2)%nat. intros j J.
 rewrite lin3e524_update.exit_mass by assumption. rewrite lin3e523_paid.scaled_mass.
 generalize (vL l a r) (muL l^Z.of_nat j) (l^Z.of_nat (u-j)). clear. intros. ring.
Qed.
Lemma over_alg (g T klo zu w lm kp x M X:Z) :
 0<=zu -> 0<=T -> 2^40<=g -> X=68719476736*(zu*w) -> klo*zu<=16336*T -> 0<=kp<=T -> 4*M<=X -> 1<lm ->
 (lm-1)*x+kp=g*T -> 2^40*(lm*68719476736*16336)*w<=4*(2^40-1)*(g*klo) -> 0<X -> M<x.
Proof.
 intros Z0 T0 G EX KL [K0 K1] HM L E N X0. change (2^40) with 1099511627776 in *. change (1099511627776-1) with 1099511627775 in N.
 assert (A:1099511627776*(lm*68719476736*16336)*w*zu<=4*1099511627775*(g*klo)*zu) by (apply Z.mul_le_mono_nonneg_r;assumption).
 assert (B:g*(klo*zu)<=g*(16336*T)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact KL]).
 assert (C:1099511627776*lm*X<=4*1099511627775*(g*T)).
 { rewrite EX. replace (g*(klo*zu)) with (g*klo*zu) in B by ring. replace (g*(16336*T)) with (16336*(g*T)) in B by ring.
   replace (1099511627776*lm*(68719476736*(zu*w))) with (1099511627776*(lm*68719476736)*w*zu) by ring.
   replace (1099511627776*(lm*68719476736*16336)*w*zu) with (16336*(1099511627776*(lm*68719476736)*w*zu)) in A by ring. lia. }
 assert (D:1099511627776*T<=g*T) by (apply Z.mul_le_mono_nonneg_r;assumption).
 assert (F:(lm*X)<=4*((lm-1)*x)) by lia.
 assert (H:(lm-1)*X<4*((lm-1)*x)) by lia.
 assert (I:(lm-1)*X<(lm-1)*(4*x)) by lia. apply Z.mul_lt_mono_pos_l in I;lia.
Qed.
Lemma under_alg (g T khi zu w lm kp x X:Z) :
 0<=zu -> 0<=g -> X=68719476736*(zu*w) -> 16336*T<=khi*zu -> 0<=kp -> 1<lm ->
 (lm-1)*x+kp=g*T -> g*khi<=16336*((lm-1)*68719476736)*w -> x<=X.
Proof.
 intros Z0 G EX KH K0 L E N.
 assert (A:g*khi*zu<=16336*((lm-1)*68719476736)*w*zu) by (apply Z.mul_le_mono_nonneg_r;assumption).
 assert (B:g*(16336*T)<=g*(khi*zu)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (C:g*T<=(lm-1)*X).
 { rewrite EX. replace (g*(khi*zu)) with (g*khi*zu) in B by ring. replace (g*(16336*T)) with (16336*(g*T)) in B by ring.
   replace (16336*((lm-1)*68719476736)*w*zu) with (16336*((lm-1)*(68719476736*(zu*w)))) in A by ring. lia. }
 assert (D:(lm-1)*x<=(lm-1)*X) by lia. apply Z.mul_le_mono_pos_l in D;lia.
Qed.
Section Two.
Variables (k a b c:nat) (r:Z) (u:nat).
Local Notation d := (d3K k a b c).
Hypotheses (K:(7<=k)%nat) (R0:0<=r) (E:vL lam3 (kap3K k) r=BL k).
Local Notation g := (gainAt lam3 u (u/2)).
Lemma price_eq : (lam3-1)*rowPrice d r u+kap3K k=g*BL k.
Proof. unfold rowPrice. rewrite d3_lam,d3_kap. rewrite <-E. exact (row_mass lam3 (kap3K k) r u ltac:(pose proof lin3h36_four.lam3_sixteen as L3;clear - L3;lia)). Qed.
Lemma kap_small : 0<=kap3K k<=BL k.
Proof.
 split.
 - rewrite (kap3K_T k). apply lin3e305_room.kap_all. clear - K. lia.
 - rewrite <-E. unfold vL. pose proof lin3h36_four.lam3_sixteen as L3. clear - R0 L3. nia.
Qed.
Lemma base_n : 0<=BL k.
Proof. pose proof kap_small as [A B]. clear - A B. lia. Qed.
Lemma power_unit : 4^Z.of_nat (dP d)=68719476736*(unit2 k*base_power k).
Proof. exact (lin3h87_block.top_unit2 k). Qed.
Lemma regular_line : 16336*BL k=lin3e549_second.basePrice k.
Proof. exact (eq_sym (lin3h68_price.base_scale true k ltac:(clear - K;lia))). Qed.
Theorem line_over : 2^40<=g ->
 2^40*(lam3*68719476736*16336)*base_power k<=4*(2^40-1)*(g*KLO2 k) -> M3K k<rowPrice d r u.
Proof.
 intros G N. pose proof lin3h36_four.lam3_sixteen as L3.
 assert (X0:0<4^Z.of_nat (dP d)) by (apply Z.pow_pos_nonneg;clear;lia).
 refine (over_alg g (BL k) (KLO2 k) (unit2 k) (base_power k) lam3 (kap3K k) _ (M3K k) (4^Z.of_nat (dP d))
   (lin3h87_block.unit2_nonneg k) base_n G power_unit _ kap_small _ ltac:(clear - L3;lia) price_eq N X0).
 - rewrite regular_line. exact (proj1 (lin3h87_block.base_bracket k ltac:(clear - K;lia) (lin3w07_sharp.base_big k K))).
 - unfold lin3e40_l3.M3K. change (dP d) with (PL k 2). generalize (4^Z.of_nat (PL k 2)). generalize (PL k 2). clear. intros p x.
   pose proof (Z.mul_div_le (x-(12*Z.of_nat p+16)) 4 ltac:(lia)). lia.
Qed.
Theorem line_under : g*KHI2 k<=16336*((lam3-1)*68719476736)*base_power k -> rowPrice d r u<=4^Z.of_nat (dP d).
Proof.
 intro N. pose proof lin3h36_four.lam3_sixteen as L3.
 refine (under_alg g (BL k) (KHI2 k) (unit2 k) (base_power k) lam3 (kap3K k) _ _
   (lin3h87_block.unit2_nonneg k) (gain_nn lam3 _ _ ltac:(clear - L3;lia)) power_unit _ (proj1 kap_small) ltac:(clear - L3;lia) price_eq N).
 rewrite regular_line. exact (proj2 (lin3h87_block.base_bracket k ltac:(clear - K;lia) (lin3w07_sharp.base_big k K))).
Qed.
End Two.
Local Notation h17 := (4096*52+2386)%nat.
Local Notation g6 := (4*h17+18)%nat.
Local Notation g5 := (4*g6+99)%nat.
Local Notation g4 := (4*g5+1455)%nat.
Local Notation g3 := (4*g4+(4096*5+2627))%nat.
Local Notation g2x := (4*g3+(4096*90+1711))%nat.
Local Notation ul := (8+4*S g2x)%nat.
Local Notation d2 := (d3K (level 13) 25 25 0).
Local Notation amK := (@lin3h22_values.amountAt true (level 13) 0).
Lemma gain_lean : gainAt (lamT 1) ul (ul/2)=muL (lamT 1)^442088156*lamT 1^442088156*1.
Proof.
 exact (lin3w08_rows.gain_at 1 ul (4+2*S g2x) 442088156 442088156 (half_of ul (4+2*S g2x) ltac:(clear;lia)) ltac:(clear;lia) ltac:(clear;lia)).
Qed.
Lemma klo_pos : 0<=KLO2 17. Proof. vm_compute. discriminate. Qed.
Lemma khi_pos : 0<=KHI2 17. Proof. vm_compute. discriminate. Qed.
From L3 Require Import lin3w08_pow.
Lemma number_over : 2^40*(lamT 1*68719476736*16336)*2^131712330407<=4*(2^40-1)*(muL (lamT 1)^442088156*lamT 1^442088156*KLO2 17).
Proof.
 apply (le_bounds _ _ (mulU (mulU (upN (2^40,0)) (mulU (mulU (lamU 1) (upN (68719476736,0))) (upN (16336,0)))) (1,131712330407))
   (mulD (dnN (4*(2^40-1),0)) (gainD 1 442088156 442088156 (KLO2 17)))).
 - assert (L:0<=lamT 1) by (pose proof (lamT_low 1);lia).
   assert (A:UB (lamT 1*68719476736*16336) (mulU (mulU (lamU 1) (upN (68719476736,0))) (upN (16336,0)))).
   { apply mulU_ok;[apply Z.mul_nonneg_nonneg;[exact L|discriminate]|discriminate| |apply UB_const;discriminate].
     apply mulU_ok;[exact L|discriminate|apply lamU_ok|apply UB_const;discriminate]. }
   apply mulU_ok;[|apply p2n| |apply UB_two;discriminate].
   + apply Z.mul_nonneg_nonneg;[apply p2n|]. apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[exact L|discriminate]|discriminate].
   + apply mulU_ok;[apply p2n|apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[exact L|discriminate]|discriminate]|apply UB_const;apply p2n|exact A].
 - apply mulD_ok;[apply LB_const;vm_compute;discriminate|apply gainD_ok;exact klo_pos].
 - vm_compute. reflexivity.
Qed.
Lemma number_under : muL (lamT 1)^442088156*lamT 1^442088156*KHI2 17<=16336*((lamT 1-1)*68719476736)*2^131712330407.
Proof.
 assert (E:16336*((lamT 1-1)*68719476736)=16336*((lam3-1)*68719476736)) by (rewrite lam3_T;reflexivity). rewrite E.
 assert (P:0<=16336*((lam3-1)*68719476736)) by (vm_compute;discriminate).
 apply (le_bounds _ _ (gainU 1 442088156 442088156 (KHI2 17)) (mulD (dnN (16336*((lam3-1)*68719476736),0)) (1,131712330407))).
 - apply gainU_ok. exact khi_pos.
 - apply mulD_ok;[apply LB_const;exact P|apply LB_two;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma amount_nn : 0<=amK.
Proof.
 pose proof (proj2 (proj2 (proj2 (lin3i37_row.rect_viable _ _ _ _ _ lin3w08_rows.rect_two17d)))) as H. cbv beta in H.
 refine (Z.le_trans _ _ _ _ H). change (dlo d2) with (lin3e40_l3.lo3K 17). unfold lin3e40_l3.lo3K. apply N2Z.is_nonneg.
Qed.
Lemma base_seventeen : vL lam3 (kap3K 17) amK=BL 17.
Proof. exact lin3w08_rows.base_two17. Qed.
Lemma gain_lean3 : gainAt lam3 ul (ul/2)=muL (lamT 1)^442088156*lamT 1^442088156.
Proof. rewrite lam3_T,gain_lean. apply Z.mul_1_r. Qed.
Lemma power17 : base_power 17=2^131712330407.
Proof. unfold lin3e309_factors.base_power. rewrite lin3w08_turn.scale17. reflexivity. Qed.
Lemma gain_40 : 2^40<=muL (lamT 1)^442088156*lamT 1^442088156.
Proof. rewrite <-(Z.mul_1_r (muL (lamT 1)^442088156*lamT 1^442088156)).
 apply (Z.le_trans _ (2^131712329808));[apply Z.pow_le_mono_r;[reflexivity|discriminate]|].
 apply gain_ge;[discriminate|vm_compute;reflexivity].
Qed.
Theorem lean_over : M3K 17<rowPrice d2 amK ul.
Proof.
 apply (line_over 17 25 25 0 amK ul ltac:(clear;lia) amount_nn base_seventeen).
 - rewrite gain_lean3. exact gain_40.
 - rewrite gain_lean3,power17,lam3_T. exact number_over.
Qed.
Theorem lean_low : rowPrice d2 amK ul<=4^Z.of_nat (dP d2).
Proof.
 apply (line_under 17 25 25 0 amK ul ltac:(clear;lia) amount_nn base_seventeen).
 rewrite gain_lean3,power17,lam3_T. exact number_under.
Qed.
Lemma lean_pos : 0<=rowPrice d2 amK ul.
Proof.
 refine (Z.le_trans _ _ _ _ (Z.lt_le_incl _ _ lean_over)). unfold lin3e40_l3.M3K.
 pose proof (lin3e38_sz.L_A (PL 17 2) (lin3e38_lvl.regPL 17 2 ltac:(clear;lia))) as A.
 pose proof (lin3w09_rect.four_big (PL 17 2) (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 10 976) eq_refl) (proj1 (lin3e38_lvl.regPL 17 2 ltac:(clear;lia))))) as B.
 pose proof (proj1 (lin3e38_lvl.regPL 17 2 ltac:(clear;lia))) as C.
 revert B C. generalize (4^Z.of_nat (PL 17 2)). generalize (PL 17 2). clear. intros p x B C. apply Z.div_pos;lia.
Qed.
