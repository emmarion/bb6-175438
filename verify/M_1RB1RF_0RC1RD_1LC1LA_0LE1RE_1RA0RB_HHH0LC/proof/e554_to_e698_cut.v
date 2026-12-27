(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e221_to_e613_wide e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes
 e252_to_e391_range e290_to_e549_weight e305_to_e311_small e305_to_e568_ratio e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input
 e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e516_to_e715_compare e547_to_h17_limit
 e83_to_e89_tokj.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e554_actual.
Import lin3e530_ledger lin3e525_tick lin3e39_inst lin3e20_zone lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e552_start lin3e554_source lin3e503_direct
 lin3e554_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice inputAt.
Definition secondBill ka r rs (a:option N) :=
 (forall i j k,budgeted (d3K ka i j k) r rs) /\
 match a with
 | Some _ => merge_test (upstairs ka) (D03K ka) (lastPaid (upstairs ka) r rs)
 | None => True end.
Definition secondTests ka u := upperTests ka u /\ (u mod 2=0 -> mergeUpper ka u).
Lemma bill_equiv ka u a :
 6<=ka -> spare a=u mod 2 ->
 (secondBill ka (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u) a <->
 secondTests ka u).
Proof.
 intros K E. assert (P:4<=upstairs ka) by (unfold upstairs,Pnx;lia).
 unfold secondBill,secondTests.
 rewrite <-scan_tests,<-test_equiv by exact P. rewrite <-upper_merge_test.
 split.
 - intros [H B]. split;[exact (proj2 (proj2 (H 0 0 0)))|].
   intro M. destruct a;[exact B|cbn [spare] in E;lia].
 - intros [H B]. split.
   + intros i j k. exact (conj (lvg3_T ka ltac:(lia)) (conj P H)).
   + destruct a;[apply B;exact (eq_sym E)|exact I].
Qed.
End lin3e554_actual.

Module lin3e644_floor.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e302_positive lin3e39_inst lin3e39_sz lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e42_fast lin3e20_zone
 lin3e305_poly lin3e305_room lin3e311_factor lin3e311_kappa lin3e550_scale lin3e555_order.
Local Opaque factor lamNext lamT kapT row_scale.
Lemma kappa_limit k i : (6<=k)%nat -> kapT k i<=row_scale k i.
Proof. intro K. induction i;[apply root_constant|apply next_constant];auto;lia. Qed.
Lemma charge_short l x p k :
 2<=l -> 0<=p -> 24*p+32<=x -> k<=l*x ->
 spread l*((l-1)*(18*p+166+64*x)+10*k) <= 2^20*x^3*l^3*lamNext l^2*l^2.
Proof.
 intros L P X K. pose proof (spread_size l L) as [U V].
 assert (D:(l-1)*(18*p+166+64*x)+10*k<=90*l*x) by nia.
 eapply Z.le_trans with (32*l^3*(90*l*x)).
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V].
 - replace (32*l^3*(90*l*x)) with (2880*x*l^3*1*l) by ring.
   pose proof (lamNext_ge l L).
   assert (T:x<=x^3) by (replace x with (x^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   assert (G:l<=l^2) by (replace l with (l^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   apply Z.mul_le_mono_nonneg;[(clear - D K L P T U V X;nia)| |(clear - L;lia)|exact G].
   apply Z.mul_le_mono_nonneg;[(clear - D K L P T U V X;nia)| |(clear;lia)|(clear - H L;nia)].
   apply Z.mul_le_mono_nonneg;lia.
Qed.
Local Transparent row_scale.
Lemma short_floor k i V :
 (3<=k)%nat -> kapT k i<=row_scale k i -> 0<V ->
 let P:=PL k (S i) in
 vL (lamT (S i)) (kapT k (S i)) (9*Z.of_nat (Pnx P)+111)<=factor P (lamT i)*(lamT i^2*V).
Proof.
 intros K A B P. pose proof (lamT_ge i) as L.
 pose proof (regA_PL k (S i) K) as R. fold P in R.
 pose proof (wide_size P (proj1 R)) as H.
 pose proof (cost_all P R) as C.
 unfold row_scale in A. fold P in A.
 unfold vL. rewrite Z.add_comm,kapT_S,lamT_S,kapLv_form. fold P.
 fold (spread (lamT i)).
 replace (9*Z.of_nat (Pnx P)+111-4-CONL P) with
    (18*Z.of_nat P+166+64*4^Z.of_nat P) by (unfold Pnx;lia).
 eapply Z.le_trans;[exact (charge_short (lamT i) (4^Z.of_nat P) (Z.of_nat P) (kapT k i) L ltac:(lia) ltac:(lia) A)|].
 apply Z.mul_le_mono_nonneg.
 - pose proof (lamNext_ge _ L). repeat apply Z.mul_nonneg_nonneg;try (apply Z.pow_nonneg);(clear - H0 L;lia).
 - exact (factor_floor P _ L).
 - apply Z.pow_nonneg;lia.
 - replace (lamT i^2) with (lamT i^2*1) at 1 by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|lia].
Qed.
Lemma any_floor k i V h :
 (6<=k)%nat -> 0<V -> (h=3 \/ h=5)%nat ->
 let P:=PL k (S i) in
 vL (lamT (S i)) (kapT k (S i)) (9*Z.of_nat (Pnx P)+111)<=
  factor P (lamT i)*(gainAt (lamT i) (h-1) (h/2-1)*V).
Proof.
 intros K B E P. pose proof (lamT_ge i) as G.
 eapply Z.le_trans;[exact (short_floor k i V ltac:(lia) (kappa_limit _ _ K) B)|].
 apply Z.mul_le_mono_nonneg_l;[exact (Z.lt_le_incl _ _ (factor_pos _ _ G))|].
 apply Z.mul_le_mono_nonneg_r;[lia|].
 replace (lamT i^2) with (gainAt (lamT i) 2 0) by
    (unfold gainAt;rewrite Z.pow_0_r,Z.mul_1_l;reflexivity).
 destruct E as [->| ->];apply gain_order;try assumption;cbn;lia.
Qed.
End lin3e644_floor.

Module lin3e698_cut.
Import lin3e27_geo lin3e39_inst lin3e83_law lin3e305_room lin3e305_transfer lin3e309_factors lin3e549_second lin3e549_gate lin3e549_normal
 lin3e549_curve lin3e550_gain lin3e555_order.
Local Opaque basePrice row_scale base_power root_power lin3e547_product.startMass pK lam3 lin3e302_pure.factor lin3e304_many.threshold accepts.
Lemma small_test l u j V M :
 2<=l -> (j<=u)%nat -> gainAt l u j*V<M ->
 priceTest l M (l^Z.of_nat u*V) j.
Proof.
 intros L J B. unfold priceTest.
 replace (Z.of_nat u) with (Z.of_nat j+Z.of_nat (u-j)) by lia.
 rewrite Z.pow_add_r by lia.
 apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ (Z.pow_pos_nonneg l (Z.of_nat j) ltac:(lia) ltac:(lia)))) in B.
 unfold gainAt in B.
 replace (muL l^Z.of_nat j*(l^Z.of_nat j*l^Z.of_nat (u-j)*V))
   with (l^Z.of_nat j*(muL l^Z.of_nat j*l^Z.of_nat (u-j)*V)) by ring. exact B.
Qed.
Local Transparent pK accepts base_power.
End lin3e698_cut.
