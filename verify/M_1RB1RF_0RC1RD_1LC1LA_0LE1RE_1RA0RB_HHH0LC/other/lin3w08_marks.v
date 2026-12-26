From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e27_geo lin3e302_pure lin3e305_poly lin3e305_room lin3e309_factors lin3e318_three lin3e35_kap lin3e38_lvl lin3e38_sz lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e514_deficit lin3e555_order lin3e565_seed lin3e570_ready lin3e573_order lin3e83_law lin3e9_unit lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3h78_sharp lin3h78_wide lin3h87_block lin3h87_two lin3i27_grow lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_inst lin3i40_rows lin3i40_toll lin3i43_cut lin3i43_rows lin3w07_sharp lin3w08_lean lin3w08_nums lin3w08_pow lin3w08_rows lin3w09_rect.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3e38_sz lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3i27_grow lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
From L3 Require Import lin3w08_rows.
Local Notation ka := (level 13).
Local Notation d2 := (d3K (level 13) 25 25 0).
Local Notation ds := (dscG (level 13)).
Local Notation bT := (lin3i27_grow.baseT 13 d2 ds).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation base_power := lin3e309_factors.base_power.
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 13 d2 ds j)).
Local Notation h17 := (4096*52+2386)%nat.
Local Notation g6 := (4*h17+18)%nat.
Local Notation g5 := (4*g6+99)%nat.
Local Notation g4 := (4*g5+1455)%nat.
Local Notation g3 := (4*g4+(4096*5+2627))%nat.
Local Notation g2x := (4*g3+(4096*90+1711))%nat.
Local Notation m17 := (4*S g2x+(4096*1458+3571))%nat.
Local Notation u2 := (thirdDate (S g2x)).
Local Notation uf j := (thirdDate (Hf j)+qf j)%nat.
Definition Mf (j:nat) : nat := match j with O => (S g2x)%nat | S i => Hf i end.
Local Opaque lin3h22_values.amountAt lamT Z.pow.
Lemma under_alg (l g H W u w c kp x X:Z) : 0<=u -> 0<=g -> 1<l -> 0<=kp -> (l-1)*x+kp=g*W -> 16336*W<=H*u -> X=c*u*w ->
 g*H<=16336*((l-1)*7*c)*w -> x<=7*X.
Proof.
 intros U G L K E HW EX N.
 assert (A:g*(16336*W)<=g*(H*u)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (B:g*H*u<=16336*((l-1)*7*c)*w*u) by (apply Z.mul_le_mono_nonneg_r;assumption).
 assert (C:16336*((l-1)*x)<=16336*((l-1)*(7*X))).
 { rewrite EX. replace (16336*((l-1)*(7*(c*u*w)))) with (16336*((l-1)*7*c)*w*u) by ring.
   replace (g*(16336*W)) with (16336*(g*W)) in A by ring. replace (g*(H*u)) with (g*H*u) in A by ring. lia. }
 assert (D:(l-1)*x<=(l-1)*(7*X)) by lia. apply Z.mul_le_mono_pos_l in D;lia.
Qed.
Lemma mark_under d r W H c u (U':nat) : LvD d -> lin3e38_sz.RegSz (dP d) -> 2<=dlam d -> 0<=dkap d -> 0<=u ->
 vL (dlam d) (dkap d) r=W -> 16336*W<=H*u -> 4^Z.of_nat (dP d)=c*u*base_power ka ->
 dlam d^Z.of_nat U'*H<=16336*((dlam d-1)*7*c)*base_power ka -> valueAt d r U' 0<=APz (dP d).
Proof.
 intros D Sz L Kp U EW HW EX N. pose proof (lin3i43_cut.mass_at d r U' 0 D (Nat.le_0_l _)) as Mv.
 rewrite EW,lin3i43_cut.gain_zero in Mv. unfold vL in Mv at 1.
 rewrite (lin3h78_wide.ap_form (dP d) Sz).
 assert (P0:0<=dlam d^Z.of_nat U') by (apply Z.pow_nonneg;lia).
 pose proof (under_alg (dlam d) _ H W u _ c (dkap d) _ _ U P0 ltac:(lia) Kp Mv HW EX N) as B.
 pose proof (lin3w09_rect.four_big (dP d) (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 10 976) eq_refl) (proj1 Sz))) as F.
 pose proof (proj1 Sz) as S9. revert B F S9. generalize (valueAt d r U' 0) (4^Z.of_nat (dP d)) (dP d). clear. intros. lia.
Qed.
Definition massUp k j H c : Prop := exists u, 0<=u /\ 16336*WG k j<=H*u /\ 4^Z.of_nat (PL k (S (S (S (S j)))))=c*u*base_power k.
Definition liftH l H := 2^30*l^3*lamNext l^2*(muL l*l^3)*H.
Lemma lift_alg (F W H u X c w l3 n2 a:Z) : 0<=a -> 0<=X -> 0<=l3 -> 0<=n2 -> 0<=W -> F<=2^30*X^3*l3*n2 -> 16336*W<=H*u ->
 16336*(F*(a*W))<=2^30*l3*n2*a*H*(X^3*u).
Proof.
 intros A X0 L N W0 HF HW. assert (X3:0<=X^3) by (apply Z.pow_nonneg;assumption). assert (T:0<=2^30) by (apply Z.pow_nonneg;lia).
 assert (B:F*(a*W)<=2^30*X^3*l3*n2*(a*W)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;assumption|exact HF]).
 assert (C:(2^30*X^3*l3*n2*a)*(16336*W)<=(2^30*X^3*l3*n2*a)*(H*u)).
 { apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;assumption|exact HW]. }
 replace ((2^30*X^3*l3*n2*a)*(16336*W)) with (16336*(2^30*X^3*l3*n2*(a*W))) in C by ring.
 replace (2^30*l3*n2*a*H*(X^3*u)) with ((2^30*X^3*l3*n2*a)*(H*u)) by ring. lia.
Qed.
Lemma lift_mass l P F W H c u w V : 2<=l -> 0<=W -> F=factor P l -> V=F*(cfL l 4 1*W) -> 0<=u -> 16336*W<=H*u -> 4^Z.of_nat P=c*u*w ->
 exists u',0<=u' /\ 16336*V<=liftH l H*u' /\ 4^Z.of_nat (Pnx P)=65536*c*u'*w.
Proof.
 intros L W0 -> -> U HW EX. assert (X0:0<=4^Z.of_nat P) by (apply Z.pow_nonneg;lia).
 assert (A0:0<=muL l*l^3) by (apply Z.mul_nonneg_nonneg;[unfold muL;lia|apply Z.pow_nonneg;lia]).
 exists ((4^Z.of_nat P)^3*u). split;[apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact X0|exact U]|]. split.
 - rewrite cf41. unfold liftH. apply (lift_alg _ W H u _ c w);[exact A0|exact X0|apply Z.pow_nonneg;lia
    |apply Z.pow_nonneg;unfold lamNext,muL;nia|exact W0|exact (lin3e305_poly.factor_bound P l L)|exact HW].
 - rewrite lin3h78_sharp.pow_next. revert EX. generalize (4^Z.of_nat P). clear. intros X EX.
   replace (X^4) with (X^3*X) by ring. rewrite EX at 2. ring.
Qed.
Lemma cube_nn x : 0<=x -> 0<=x*x*x.
Proof. intro H. apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;exact H|exact H]. Qed.
Lemma mass_third k : (7<=k)%nat -> 16336*TBL k<=lin3h78_sharp.KHI k*lin3h78_sharp.unitZ k /\ 4^Z.of_nat (PL k 3)=2^52*lin3h78_sharp.unitZ k*base_power k /\
 0<=lin3h78_sharp.unitZ k.
Proof.
 intro K. split;[|split].
 - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (proj2 (lin3h78_sharp.third_bracket k ltac:(clear - K;lia) (lin3w07_sharp.base_big k K)))).
   exact (eq_sym (lin3h70_third.third_scaleL true k ltac:(clear - K;lia))).
 - change (PL k 3) with (Pnx (PL k 2)). rewrite lin3h78_sharp.pow_next.
   pose proof (lin3h87_block.top_unit2 k) as E. change (lin3e514_deficit.upstairs k) with (PL k 2) in E.
   unfold lin3h78_sharp.unitZ. cbv zeta. change (lin3e514_deficit.upstairs k) with (PL k 2).
   unfold lin3h87_block.unit2 in E. cbv zeta in E. revert E.
   generalize (4^Z.of_nat (PL k 2)) (4^Z.of_nat (upperP k)) (4^Z.of_nat (PK k)) (base_power k). clear. intros X y a w E.
   replace (X^4) with (X^3*X) by ring. rewrite E at 2. change (2^52) with (65536*68719476736). ring.
 - pose proof (lin3h87_block.unit2_nonneg k) as U.
   change (lin3h78_sharp.unitZ k) with (4^Z.of_nat (lin3e514_deficit.upstairs k)*4^Z.of_nat (lin3e514_deficit.upstairs k)*4^Z.of_nat (lin3e514_deficit.upstairs k)*lin3h87_block.unit2 k).
   apply Z.mul_nonneg_nonneg;[|exact U]. apply cube_nn. apply Z.pow_nonneg. clear. lia.
Qed.
Definition mass_three := mass_third 17 (proj1 (Nat.leb_le 7 17) eq_refl).
Lemma tbl_nn : 0<=TBL 17. Proof. exact (Z.lt_le_incl _ _ (lin3h70_third.third_positiveL true 17 ltac:(clear;lia))). Qed.
Definition H4 := liftH (lamT 2) (lin3h78_sharp.KHI 17).
Definition H5 := liftH (lamT 3) H4.
Definition H6 := liftH (lamT 4) H5.
Definition H7 := liftH (lamT 5) H6.
Lemma mass_four : massUp 17 0 H4 (65536*2^52).
Proof.
 destruct mass_three as (A & B & C). pose proof (lin3e40_w4.lamT_ge 2) as L.
 refine (lift_mass (lamT 2) (PL 17 3) _ (TBL 17) _ _ _ _ _ L tbl_nn eq_refl _ C A B).
 change (WG 17 0) with (factor (PL 17 3) (lamT 2)*(cfL (lamT 2) 4 1*W4 17 (lin3h30_ladder.coefAt 4 1))). rewrite unit_three. reflexivity.
Qed.
Lemma mass_next j H c : (j<=9)%nat -> massUp 17 j H c -> massUp 17 (S j) (liftH (lamT (S (S (S j)))) H) (65536*c).
Proof.
 intros J (u & U & A & B). pose proof (lin3e40_w4.lamT_ge (S (S (S j)))) as L.
 refine (lift_mass (lamT (S (S (S j)))) (PL 17 (S (S (S (S j))))) _ (WG 17 j) _ _ _ _ _ L (wg_nn j J) eq_refl _ U A B).
 change (WG 17 (S j)) with (factor (dP (rowG 17 j)) (dlam (rowG 17 j))*(cfL (dlam (rowG 17 j)) 4 1*WG 17 j)).
 rewrite (row_lam 17 lin3e40_x.ucf3A (17+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j),(row_size 17 j). reflexivity.
Qed.
From L3 Require Import lin3w08_pow.
Lemma lam_nn i : 0<=lamT i. Proof. pose proof (lin3e40_w4.lamT_ge i). lia. Qed.
Lemma mu_nn i : 0<=muL (lamT i). Proof. pose proof (lin3e40_w4.lamT_ge i). unfold muL. lia. Qed.
Definition liftU i (h:fl) := mulU (mulU (mulU (mulU (1,30) (powU (lamU i) 3)) (powU (lamU (S i)) 2)) (mulU (muU (lamU i)) (powU (lamU i) 3))) h.
Lemma liftU_ok i H h : 0<=H -> UB H h -> UB (liftH (lamT i) H) (liftU i h).
Proof.
 intros P U. unfold liftH,liftU. rewrite <-(lin3e41_fin.lamT_S i).
 pose proof (lam_nn i) as L. pose proof (lam_nn (S i)) as L'. pose proof (mu_nn i) as M.
 assert (A1:0<=2^30) by (vm_compute;discriminate).
 assert (A2:0<=lamT i^3) by exact (Z.pow_nonneg _ _ L). assert (A3:0<=lamT (S i)^2) by exact (Z.pow_nonneg _ _ L').
 assert (A4:0<=muL (lamT i)*lamT i^3) by exact (Z.mul_nonneg_nonneg _ _ M A2).
 assert (A5:0<=2^30*lamT i^3) by exact (Z.mul_nonneg_nonneg _ _ A1 A2).
 assert (A6:0<=2^30*lamT i^3*lamT (S i)^2) by exact (Z.mul_nonneg_nonneg _ _ A5 A3).
 pose proof (powU_ok _ _ 3 L (lamU_ok i)) as B2. pose proof (powU_ok _ _ 2 L' (lamU_ok (S i))) as B3.
 refine (mulU_ok _ _ _ _ (Z.mul_nonneg_nonneg _ _ A6 A4) P (mulU_ok _ _ _ _ A6 A4 (mulU_ok _ _ _ _ A5 A3 (mulU_ok _ _ _ _ A1 A2 _ B2) B3)
   (mulU_ok _ _ _ _ M A2 (muU_ok _ _ (lamU_ok i)) B2)) U).
 exact (UB_two 30 ltac:(discriminate)).
Qed.
Lemma lift_nn i H : 0<=H -> 0<=liftH (lamT i) H.
Proof.
 intro P. unfold liftH. rewrite <-(lin3e41_fin.lamT_S i).
 repeat first [apply Z.mul_nonneg_nonneg|apply Z.pow_nonneg|exact (lam_nn i)|exact (lam_nn (S i))|exact (mu_nn i)|exact P|lia].
Qed.
Lemma khi3_nn : 0<=lin3h78_sharp.KHI 17. Proof. vm_compute. discriminate. Qed.
Definition F3 := upN (lin3h78_sharp.KHI 17,0).
Lemma f3 : UB (lin3h78_sharp.KHI 17) F3. Proof. exact (UB_const _ khi3_nn). Qed.
Lemma f4 : UB H4 (liftU 2 F3). Proof. exact (liftU_ok 2 _ _ khi3_nn f3). Qed.
Lemma h4_nn : 0<=H4. Proof. exact (lift_nn 2 _ khi3_nn). Qed.
Lemma f5 : UB H5 (liftU 3 (liftU 2 F3)). Proof. exact (liftU_ok 3 _ _ h4_nn f4). Qed.
Lemma h5_nn : 0<=H5. Proof. exact (lift_nn 3 _ h4_nn). Qed.
Lemma f6 : UB H6 (liftU 4 (liftU 3 (liftU 2 F3))). Proof. exact (liftU_ok 4 _ _ h5_nn f5). Qed.
Lemma h6_nn : 0<=H6. Proof. exact (lift_nn 4 _ h5_nn). Qed.
Lemma f7 : UB H7 (liftU 5 (liftU 4 (liftU 3 (liftU 2 F3)))). Proof. exact (liftU_ok 5 _ _ h6_nn f6). Qed.
Lemma h7_nn : 0<=H7. Proof. exact (lift_nn 5 _ h6_nn). Qed.
Lemma low_test i p H h c X : 0<=H -> UB H h -> 0<=c -> 0<=X -> leF (mulU (powU (lamU i) p) h) (mulD (mulD (lamD i) (dnN (c,0))) (1,X))=true ->
 lamT i^Zpos p*H<=lamT i*c*2^X.
Proof.
 intros P U C0 X0 T. apply (le_bounds _ _ _ _ (mulU_ok _ _ _ _ (Z.pow_nonneg _ _ (lam_nn i)) P (powU_ok _ _ _ (lam_nn i) (lamU_ok i)) U)
   (mulD_ok _ _ _ _ (mulD_ok _ _ _ _ (lamD_ok i) (LB_const c C0)) (LB_two X X0)) T).
Qed.
Lemma mark_three : lamT 2^221044075*lin3h78_sharp.KHI 17<=16336*((lamT 2-1)*7*2^52)*2^131712330407.
Proof.
 assert (P:0<=16336*((lamT 2-1)*7*2^52)) by (vm_compute;discriminate).
 apply (le_bounds _ _ (mulU (powU (lamU 2) 221044075) F3) (mulD (dnN (16336*((lamT 2-1)*7*2^52),0)) (1,131712330407))).
 - exact (mulU_ok _ _ _ _ (Z.pow_nonneg _ _ (lam_nn 2)) khi3_nn (powU_ok _ _ _ (lam_nn 2) (lamU_ok 2)) f3).
 - exact (mulD_ok _ _ _ _ (LB_const _ P) (LB_two 131712330407 ltac:(discriminate))).
 - vm_compute. reflexivity.
Qed.
Lemma mark_4 : lamT 3^55168430*H4<=lamT 3*(8168*7*2^68)*2^131712330407.
Proof. apply (low_test 3 55168430 _ _ (8168*7*2^68) 131712330407 h4_nn f4);[discriminate|discriminate|vm_compute;reflexivity]. Qed.
Lemma mark_5 : lamT 4^13786330*H5<=lamT 4*(8168*7*2^84)*2^131712330407.
Proof. apply (low_test 4 13786330 _ _ (8168*7*2^84) 131712330407 h5_nn f5);[discriminate|discriminate|vm_compute;reflexivity]. Qed.
Lemma mark_6 : lamT 5^3446218*H6<=lamT 5*(8168*7*2^100)*2^131712330407.
Proof. apply (low_test 5 3446218 _ _ (8168*7*2^100) 131712330407 h6_nn f6);[discriminate|discriminate|vm_compute;reflexivity]. Qed.
Lemma mark_7 : lamT 6^861529*H7<=lamT 6*(8168*7*2^116)*2^131712330407.
Proof. apply (low_test 6 861529 _ _ (8168*7*2^116) 131712330407 h7_nn f7);[discriminate|discriminate|vm_compute;reflexivity]. Qed.
Lemma mark_two : lamT 1^890151843<=2^131712329737.
Proof. rewrite <-(Z.mul_1_r (lamT 1^890151843)). apply Z.lt_le_incl. apply (pow_lt (lamT 1) (lamU 1) 890151843 1 _ (lam_nn 1) ltac:(discriminate) (lamU_ok 1)). vm_compute. reflexivity. Qed.
Theorem under_two : valueAt d2 (am ka 0) m17 0<=APz (dP d2).
Proof.
 destruct rect_two17d as (D & _ & _ & _ & HW & _). rewrite lin3h87_two.unit_two in HW.
 destruct (lin3e318_three.middle_rapid ka 25 25 0 ltac:(clear;unfold level;lia)) as (_ & _ & _ & MA & _). rewrite (lin3i43_rows.dm3 ka 25 25 0) in MA.
 refine (Z.le_trans _ _ _ _ MA).
 pose proof (lin3i43_cut.mass_at d2 (am ka 0) m17 0 D (Nat.le_0_l _)) as Mv.
 rewrite (d3_lam ka 25 25 0),(d3_kap ka 25 25 0) in Mv.
 revert Mv. generalize (valueAt d2 (am ka 0) m17 0). intros v Mv. rewrite base_two17 in Mv.
 assert (E:Z.of_nat m17=890151843) by (clear;lia).
 assert (X1:4+131712329737+(587+2*Z.of_nat ka)<=pK ka) by (clear;rewrite pK17,ka_val;lia).
 assert (G:lam3^Z.of_nat m17<=2^131712329737) by (rewrite E,lam3_T;exact mark_two).
 exact (lin3i43_rows.top_twoG ka m17 131712329737 v K7 ltac:(clear;lia) X1 G HW Mv).
Qed.
Lemma base17 : base_power ka=2^131712330407.
Proof. exact lin3w08_lean.power17. Qed.
Theorem under_three : valueAt (ds 0) (bT 0%nat) (Mf 0-1) 0<=APz (dP (ds 0)).
Proof.
 rewrite (lin3i27_grow.baseT_low 13 d2 ds 0).
 pose proof (lin3i40_inst.rect_low3 13 25 25 0 _ _ _ rect_three17) as R.
 pose proof (base_mass _ _ _ _ _ R) as M. destruct R as (D & (Sz & _) & _).
 destruct (lin3i43_rows.coordS0 ka) as (El & Ek & Ep). rewrite El,Ek,unit_three in M.
 destruct mass_three as (A & B & C).
 apply (mark_under (ds 0) (xs 0%nat 0%nat) (TBL 17) (lin3h78_sharp.KHI 17) (2^52) (lin3h78_sharp.unitZ 17) _ D Sz).
 - rewrite El. exact (lin3e40_w4.lamT_ge 2).
 - rewrite Ek. apply lin3e305_room.kap_all. clear. unfold level. lia.
 - exact C.
 - rewrite El,Ek. exact M.
 - exact A.
 - rewrite Ep. exact B.
 - assert (E:Z.of_nat (Mf 0-1)=221044075) by (clear;unfold Mf;lia). rewrite E,El,base17. exact mark_three.
Qed.
Lemma half_alg l a c w : 2<=l -> 0<=c -> 0<=w -> a<=l*(8168*7*c)*w -> a<=16336*((l-1)*7*c)*w.
Proof.
 intros L C W H. refine (Z.le_trans _ _ _ H _). apply Z.mul_le_mono_nonneg_r;[exact W|].
 replace (l*(8168*7*c)) with ((8168*7*c)*l) by ring. replace (16336*((l-1)*7*c)) with ((8168*7*c)*(2*(l-1))) by ring.
 apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma under_tower i H c : (i<=3)%nat -> massUp 17 i H c -> 0<=c ->
 lamT (S (S (S i)))^Z.of_nat (Mf (S i)-1)*H<=lamT (S (S (S i)))*(8168*7*c)*2^131712330407 ->
 valueAt (ds (S i)) (bT (S i)) (Mf (S i)-1) 0<=APz (dP (ds (S i))).
Proof.
 intros I (u & U & A & B) C0 N.
 rewrite (lin3i27_grow.baseT_low 13 d2 ds (S i)).
 pose proof (rect_lowW 13 25 25 0 Uf Kf i (rects_tower17 i ltac:(clear - I;lia))) as R.
 pose proof (base_mass _ _ _ _ _ R) as M. destruct R as (D & (Sz & _) & _).
 destruct (lin3i43_rows.coordSS ka i) as (El & Ek & Ep). rewrite El,Ek in M.
 apply (mark_under (ds (S i)) (xs (S i) 0%nat) (WG 17 i) H c u _ D Sz).
 - rewrite El. exact (lin3e40_w4.lamT_ge _).
 - rewrite Ek. apply lin3e305_room.kap_all. clear. unfold level. lia.
 - exact U.
 - rewrite El,Ek. exact M.
 - exact A.
 - rewrite Ep. exact B.
 - rewrite El,base17. apply half_alg;[exact (lin3e40_w4.lamT_ge _)|exact C0|apply Z.pow_nonneg;clear;lia|exact N].
Qed.
Definition mass_five := mass_next 0 _ _ (Nat.le_0_l _) mass_four.
Definition mass_six := mass_next 1 _ _ (proj1 (Nat.leb_le 1 9) eq_refl) mass_five.
Definition mass_seven := mass_next 2 _ _ (proj1 (Nat.leb_le 2 9) eq_refl) mass_six.
Theorem under_four : valueAt (ds 1) (bT 1%nat) (Mf 1-1) 0<=APz (dP (ds 1)).
Proof.
 apply (under_tower 0 H4 (65536*2^52) ltac:(clear;lia) mass_four ltac:(vm_compute;discriminate)).
 assert (E:Z.of_nat (Mf 1-1)=55168430) by (clear;unfold Mf,Hf;lia). rewrite E.
 assert (F:8168*7*(65536*2^52)=8168*7*2^68) by (vm_compute;reflexivity). rewrite F. exact mark_4.
Qed.
Theorem under_five : valueAt (ds 2) (bT 2%nat) (Mf 2-1) 0<=APz (dP (ds 2)).
Proof.
 apply (under_tower 1 H5 (65536*(65536*2^52)) ltac:(clear;lia) mass_five ltac:(vm_compute;discriminate)).
 assert (E:Z.of_nat (Mf 2-1)=13786330) by (clear;unfold Mf,Hf;lia). rewrite E.
 assert (F:8168*7*(65536*(65536*2^52))=8168*7*2^84) by (vm_compute;reflexivity). rewrite F. exact mark_5.
Qed.
Theorem under_six : valueAt (ds 3) (bT 3%nat) (Mf 3-1) 0<=APz (dP (ds 3)).
Proof.
 apply (under_tower 2 H6 (65536*(65536*(65536*2^52))) ltac:(clear;lia) mass_six ltac:(vm_compute;discriminate)).
 assert (E:Z.of_nat (Mf 3-1)=3446218) by (clear;unfold Mf,Hf;lia). rewrite E.
 assert (F:8168*7*(65536*(65536*(65536*2^52)))=8168*7*2^100) by (vm_compute;reflexivity). rewrite F. exact mark_6.
Qed.
Theorem under_seven : valueAt (ds 4) (bT 4%nat) (Mf 4-1) 0<=APz (dP (ds 4)).
Proof.
 apply (under_tower 3 H7 (65536*(65536*(65536*(65536*2^52)))) ltac:(clear;lia) mass_seven ltac:(vm_compute;discriminate)).
 assert (E:Z.of_nat (Mf 4-1)=861529) by (clear;unfold Mf,Hf;lia). rewrite E.
 assert (F:8168*7*(65536*(65536*(65536*(65536*2^52))))=8168*7*2^116) by (vm_compute;reflexivity). rewrite F. exact mark_7.
Qed.
Theorem under_rows j : (j<=4)%nat -> valueAt (ds j) (bT j) (Mf j-1) 0<=APz (dP (ds j)).
Proof.
 intro J. destruct j as [|j];[exact under_three|]. destruct j as [|j];[exact under_four|]. destruct j as [|j];[exact under_five|].
 destruct j as [|j];[exact under_six|]. destruct j as [|j];[exact under_seven|]. exfalso. clear - J. lia.
Qed.
Definition jT (j:nat) : nat := (uf j/2-2)%nat.
Lemma first_two : 16*row_scale ka 1<=gainAt lam3 u2 (2+2*S g2x)*BL ka.
Proof.
 apply (lin3i43_rows.toll_twoG ka _ 131712329952 K7);[clear;lia|rewrite pK17,ka_val;clear;lia| |].
 - rewrite lam3_T. exact (lin3i43_rows.gain_nn _ _ _ (lam_nn 1) (mu_nn 1)).
 - rewrite lam3_T. apply (lin3i43_rows.drop_low (lamT 1) u2 _ (u2/2) _ 131712329956);
    [pose proof (lin3e40_w4.lamT_ge 1) as L;clear - L;lia|rewrite (half_of u2 (4+2*S g2x) ltac:(clear;unfold thirdDate;lia));clear;lia
    |apply Nat.Div0.div_le_upper_bound;clear;lia|clear;lia|reflexivity|exact g2_low].
Qed.
Lemma half_row j : (j<=4)%nat -> (5<=uf j/2)%nat /\ (uf j/2<=uf j)%nat.
Proof.
 intro J. split.
 - apply Nat.div_le_lower_bound;[discriminate|]. assert (100<=Hf j)%nat by (do 5 (destruct j as [|j];[clear;unfold Hf;lia|]);exfalso;clear - J;lia).
   unfold thirdDate. clear - H. lia.
 - apply Nat.Div0.div_le_upper_bound. clear. lia.
Qed.
Lemma first_gain i j Y : (j<=4)%nat -> 0<=Y -> 2^(Y+4)<=gainAt (lamT i) (uf j) (uf j/2) -> 2^Y<=gainAt (lamT i) (uf j) (jT j).
Proof.
 intros J Y0 G. destruct (half_row j J) as [A B].
 apply (lin3i43_rows.drop_low (lamT i) (uf j) (jT j) (uf j/2) Y (Y+4));
  [pose proof (lin3e40_w4.lamT_ge i) as L;clear - L;lia|unfold jT;clear - A;lia|exact B|exact Y0|reflexivity|exact G].
Qed.
Lemma first_three : 16*row_scale ka 2<=gainAt (lamT 2) (uf 0) (jT 0)*TBL ka.
Proof.
 apply (lin3i43_rows.toll_threeG ka _ 131712328080 K7);[clear;lia|rewrite pK17,ka_val;clear;lia|exact (lin3i43_rows.gain_nn _ _ _ (lam_nn 2) (mu_nn 2))|].
 exact (first_gain 2 0 131712328080 ltac:(clear;lia) ltac:(clear;lia) g3_low).
Qed.
Lemma first_four : 16*(lamT 3*4^Z.of_nat (PL ka 4))<=gainAt (lamT 3) (uf 1) (jT 1)*WG ka 0.
Proof.
 apply (bound_four ka (gainAt (lamT 2) (uf 0) (uf 0/2)) _ K7 (lin3i43_rows.gain_nn _ _ _ (lam_nn 3) (mu_nn 3)) price_3).
 apply (rel_alg _ _ _ _ _ 131712328085 131712322532 595);[clear;lia|clear;lia|exact g3_up|exact (first_gain 3 1 131712322532 ltac:(clear;lia) ltac:(clear;lia) g4_low)
   |exact lin3w08_nums.lam_2_low|exact (lam_up 2 595 ltac:(clear;lia) lin3w08_nums.lam_2_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 2))|clear;lia].
Qed.
Lemma first_five : 16*(lamT 4*4^Z.of_nat (PL ka 5))<=gainAt (lamT 4) (uf 2) (jT 2)*WG ka 1.
Proof.
 apply (bound_next ka 0 (gainAt (lamT 3) (uf 1) (uf 1/2)) _ (wg_nn 0 ltac:(clear;lia)) (lin3i43_rows.gain_nn _ _ _ (lam_nn 4) (mu_nn 4)) price_4).
 apply (rel_alg _ _ _ _ _ 131712322537 131712299744 2387);[clear;lia|clear;lia|exact g4_up|exact (first_gain 4 2 131712299744 ltac:(clear;lia) ltac:(clear;lia) g5_low)
   |exact lin3w08_nums.lam_3_low|exact (lam_up 3 2387 ltac:(clear;lia) lin3w08_nums.lam_3_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 3))|clear;lia].
Qed.
Lemma first_six : 16*(lamT 5*4^Z.of_nat (PL ka 6))<=gainAt (lamT 5) (uf 3) (jT 3)*WG ka 2.
Proof.
 apply (bound_next ka 1 (gainAt (lamT 4) (uf 2) (uf 2/2)) _ (wg_nn 1 ltac:(clear;lia)) (lin3i43_rows.gain_nn _ _ _ (lam_nn 5) (mu_nn 5)) price_5).
 apply (rel_alg _ _ _ _ _ 131712299749 131712191474 9553);[clear;lia|clear;lia|exact g5_up|exact (first_gain 5 3 131712191474 ltac:(clear;lia) ltac:(clear;lia) g6_low)
   |exact lin3w08_nums.lam_4_low|exact (lam_up 4 9553 ltac:(clear;lia) lin3w08_nums.lam_4_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 4))|clear;lia].
Qed.
Lemma first_seven : 16*(lamT 6*4^Z.of_nat (PL ka 7))<=gainAt (lamT 6) (uf 4) (jT 4)*WG ka 3.
Proof.
 apply (bound_next ka 2 (gainAt (lamT 5) (uf 3) (uf 3/2)) _ (wg_nn 2 ltac:(clear;lia)) (lin3i43_rows.gain_nn _ _ _ (lam_nn 6) (mu_nn 6)) price_6).
 apply (rel_alg _ _ _ _ _ 131712191479 131711791728 38219);[clear;lia|clear;lia|exact g6_up|exact (first_gain 6 4 131711791728 ltac:(clear;lia) ltac:(clear;lia) g7_low)
   |exact lin3w08_nums.lam_5_low|exact (lam_up 5 38219 ltac:(clear;lia) lin3w08_nums.lam_5_low)|exact (mu_ge _ (lin3e40_w4.lamT_ge 5))|clear;lia].
Qed.
