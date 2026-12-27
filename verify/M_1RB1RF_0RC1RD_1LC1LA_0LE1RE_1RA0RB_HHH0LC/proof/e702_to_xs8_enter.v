(* 11 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc e105_to_e107_skel e105_to_e707_train e110_to_h08_path
 e115_to_e362_gate e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie
 e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e229_to_e549_four e232_to_e493_land e252_to_e391_range e259_to_i38_budget
 e267_to_e581_range e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e308_factor_to_test e30_to_e40_chk e331_pack_to_pack
 e33_to_e115_p10 e33_to_e36_yz e343_to_e695_law e35_to_e702_cancel e39_to_w08_pow e424_to_e581_prices e448_to_f23_slots e450_to_xi2_site
 e457_to_i08_pass e477_to_f03_head e516_to_e715_compare e51_to_e93_frz e687_to_x04_spent e703_balance_to_balance e708_to_x04_series e713_to_e722_cap
 e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e775_to_xu2_fall e82_to_e456_cap e83_to_e89_tokj e84_to_zq_form
 e89_to_e701_range e92_to_e509_factor f11_to_f80_f12_child i05_to_w59_pinchs m1_to_m2_reent v04_band_to_bsite.
From L3 Require lin3e713_pol lin3zg_series.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e702_fund.
Import List lin3e92_crossz lin3e92_inv lin3e221_place lin3e222_pair lin3e699_pin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fourth_length ka i t :
 3<=ka -> fourthFailure ka i t -> 4100<=produced ka i t.
Proof.
 intros K (_ & ((V & C) & _) & (U & D) & _).
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (remT_range ka K (i+4) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) D) as (B & _).
 exact (proj1 (can_place ka (i+4) (S t) _ F ltac:(lia))).
Qed.
End lin3e702_fund.

Module lin3e702_merge.
Import List lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r19_jump lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e92_inv
 lin3e27_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e35_wok lin3e220_merge lin3e17_valb lin3e701_range lin3e702_origin lin3e702_cancel.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition paidLow ka i j rho n :=
 (rho<LpN (sizeM ka))%N /\
 Z.of_N (demand (PK ka) rho)=billM ka i j /\
 3*Z.of_N rho+Z.of_N n+3=gainM ka i j.
End lin3e702_merge.

Module lin3e703_carry.
Import List lin3r_rules lin3b1_jump lin3r13_psi lin3r19_jump lin3e213_contact lin3e35_kap lin3e212_merge lin3e213_pair lin3e220_merge lin3m2_ahalf
 lin3e220_choice lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e16_child lin3e20_carry lin3e27_law lin3e222_guard
 lin3e222_child lin3e222_values lin3e702_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma input_equations ka i j rho m :
 paidLow ka i j rho m -> psi (evenF (sizeM ka)) rho=psiIn ka i j.
Proof.
 intros (J & D & _).
 assert (A:(rho<=maxSN (evenF (sizeM ka)))%N)
    by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 pose proof (used_psi (evenF (sizeM ka)) rho rho (or_introl eq_refl) A (N.le_refl _)) as P.
 rewrite N.sub_diag in P. unfold demand,billM,lin3e212_merge.debit,psiIn,evenF,sizeM in *. lia.
Qed.
Theorem child_equations ka i j w rho m :
 (3<=ka)%nat -> (4100<=w)%nat -> paidLow ka i j rho m -> childOK ka i j w ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H (A & B & V) P. pose proof (input_equations _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 apply (certC_dec _ _ _ (ka+4) (ka+4) 0 (debB_cK ka K)).
 apply (certC_intro _ (sizeM ka) _ _ (childTest ka i j w)).
 - exact X.
 - unfold PK. lia.
 - exact I.
 - lia.
 - unfold evenF in U. rewrite U,Y. unfold childTest,psiIn. lia.
 - exact A.
 - rewrite Y. exact B.
 - rewrite Y. exact V.
Qed.
Lemma value_equations ka i j w rho m ct s inc :
 (4100<=w)%nat -> paidLow ka i j rho m ->
 let P:=childWidth ka in
 childChk P rho (N.of_nat (w-4)) ct=Some ((2*P+3)%nat,s,4%nat,inc,debc P) ->
 (s<=2*LpN (above ka))%N ->
 childNumbers ka i j w s (inc+m).
Proof.
 intros W M P C Y.
 pose proof (input_equations _ _ _ _ _ M) as U.
 unfold evenF in U. rewrite (proj1 (width_eq ka)) in U. fold P in U.
 destruct M as (_ & _ & G).
 destruct (e20_carry_value P rho _ ct (above ka) s 4 inc _ C Y) as (X & L).
 rewrite U in X.
 assert (E:Z.of_N (N.of_nat (w-4))=Z.of_nat w-4) by lia.
 rewrite E in X,L.
 split;[exact Y|]. split.
 - unfold childPsi15,CD. fold (childWidth ka). fold P.
   change (Z.of_nat 4) with 4 in X. rewrite X. ring.
 - rewrite cellsFN_O. rewrite psiE_cells in U.
   unfold childMass3. fold P.
   change (Z.of_nat 4) with 4 in L. lia.
Qed.
Theorem carry_equations ka i j w rho m g l Xs r :
 (3<=ka)%nat -> (4100<=w)%nat -> paidLow ka i j rho m ->
 childOK ka i j w -> ccUK ka<=Z.of_nat g ->
 (0<signedM ka i j w) /\
 exists s n, childNumbers ka i j w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G.
 destruct (child_equations _ _ _ _ _ _ K W M A) as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ K);destruct A as (H & _);lia|].
 exists s,(inc+m)%N. split.
 - exact (value_equations _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
End lin3e703_carry.

Module lin3e713_outer.
Import lin3e223_place lin3e92_inv lin3e222_pair lin3e222_guard lin3e703_open lin3e35_kap lin3e713_pol lin3e713_cap lin3e224_balance lin3e37_lean
 lin3e224_guard lin3e38_sz lin3e38_l1c lin3e701_range lin3e27_law lin3e710_exact lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque PK remT.
Lemma input_delta k i t :
 (3<=k)%nat -> carryGates k i t ->
 0<=deltaIn k (remT k i (2+t))+PE8K k.
Proof.
 intros K [H [Y _]].
 destruct (base_rem k i t K H) as (B & C & D).
 destruct H as (_ & (T & _) & U).
 pose proof (computed_gap k i t K T U) as W. unfold cycleGap in W.
 unfold childTest in Y. rewrite W,B,C,D in Y. exact Y.
Qed.
End lin3e713_outer.

Module lin3x07_fcap.
Import lin3r_rules lin3e221_blocks lin3e223_place lin3e224_rear lin3e92_inv lin3e222_child lin3e222_pair lin3e448_cross lin3e699_pin lin3e222_guard
 lin3e220_choice lin3e702_fund lin3e703_open lin3e703_carry lin3e35_kap lin3e213_train lin3e38_cyc lin3e713_pol lin3e713_cap lin3e224_balance
 lin3e37_lean lin3e224_guard lin3e38_sz lin3e38_l1c lin3e27_law lin3e93_sweep lin3e713_outer lin3v04_base lin3e701_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition mergeLift k i t :=
 fourthFailure k i t /\ valOKh k (i+6) (2+S (S t)) /\ deficit k (i+6) (2+S (S t))<=20*4^Z.of_nat (PK k).
Lemma lift_input k i t : (3<=k)%nat -> mergeLift k i t -> carryGates k i t.
Proof.
 intros K ((A & B & C & _) & V & D). exact (extended_gates k i t K (conj A (conj B C)) D).
Qed.
Theorem ascend_full k i t l r g :
 (3<=k)%nat -> mergeLift k i t -> p4 (upperP k)<=2*Z.of_nat (afterChild k g) ->
 arrival_data k (i+6) (S (S t)) ->
 let w:=produced k i t in let y:=S (S t) in
 0<signedM k (i+6) (2+y) w /\
 exists s m, carryData k i t s m /\
 before_merge k (i+6) y w l (olderGap k g r) -[tm]->+
 ascent k l (blocks k (i+6) y) s m g r.
Proof.
 intros K H G Data w y.
 pose proof (proj2 (lift_input k i t K H)) as C.
 destruct H as (A & V & D).
 pose proof (lin3e702_fund.fourth_length k i t K A) as W.
 assert (O:ccUK k<=Z.of_nat g).
 { pose proof (four_pos (upperP k)). unfold afterChild,childWidth in G. clear - G H;lia. }
 destruct (base_merge k (i+6) y K V Data ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(clear;lia)); change (2+y)%nat with (2+S (S t))%nat;(clear - D;lia))
   l w (olderGap k g r) W) as (u & x & P1 & P2 & P3 & _ & R1).
 destruct (lin3e703_carry.carry_equations k (i+6) (2+y) w u x g l (blocks k (i+6) y) r K W
   (conj P1 (conj P2 P3)) C O) as (Pos & s & m & T & R2).
 split;[exact Pos|]. exists s,m. exact (conj T (progress_trans _ _ _ _ R1 R2)).
Qed.
Theorem lift_ceiling k i t :
 (3<=k)%nat -> mergeLift k i t ->
 let x:=remT k i (2+t) in
 outputPsi k x+5*outputMass k x+60<=15*(64*p4 (upperP k)).
Proof.
 intros K H x. pose proof (lift_input k i t K H) as C.
 pose proof (input_delta _ _ _ K C) as D.
 pose proof (proj2 (proj2 (base_rem k i t K (proj1 C)))) as M.
 destruct H as (_ & _ & F). unfold deficit in F.
 change (S (S (2+t))) with (2+S (S t))%nat in M. rewrite M in F.
 unfold outputPsi,outputMass,CD.
 rewrite p4_eq,raised_power,(FF_A k K).
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) by lia.
 apply enough_gap.
 - exact (lin3e38_sz.A_big _ (regP k K)).
 - pose proof (n_A _ (regP k K)). lia.
 - unfold x. lia.
 - exact (merge_cap k K).
 - fold x in D. lia.
Qed.
End lin3x07_fcap.

Module lin3xs8_carry.
(* the climb of the merged register over the older word up to its true edge 15*Y < 44*4^(size) (crossing ratio 75/11). *)
Import lin3r_rules lin3b1_jump lin3r13_psi lin3r19_jump lin3t_round lin3e34_tr lin3e115_p10 lin3e222_pair lin3e702_fund lin3e213_contact lin3e35_kap
 lin3e212_merge lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert
 lin3e16_child lin3e20_carry lin3e27_law lin3e222_guard lin3e222_child lin3e222_values lin3e702_merge lin3e703_carry lin3e703_open lin3e703_bound
 lin3e37_lean lin3e92_inv lin3e94_reg lin3e83_law lin3e92_crossz lin3e26_step lin3e35_hcr lin3e36_yz lin3e32_scal lin3e224_balance lin3e713_pol
 lin3e713_cap lin3e713_outer lin3e38_sz lin3e38_l1c lin3e224_guard lin3e213_train lin3e214_end lin3e223_token lin3e223_place lin3e223_return
 lin3e223_cycle lin3e223_eight lin3e224_rear lin3e703_balance lin3e221_blocks lin3e221_full lin3e701_range lin3v04_base lin3e448_cross lin3e699_pin
 lin3e93_sweep lin3e9_unit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childWide ka i j w :=
 let Y:=childTest ka i j w in
 0<=Y /\ 15*Y<44*4^Z.of_nat (2*S (PK ka)+2) /\
 winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N Y mod 4^N.of_nat (S (ka+4)))=true.
Theorem expanded_edge ka (Hk:(3<=ka)%nat) u : 0 <= u -> 15*(D0K ka + 4 * reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) <= 352*m4K ka -> 15 * YzFK ka u < 44*4^Z.of_nat (2*S (PK ka)+2).
Proof.
  intros Hu Hb. pose proof (hcr0_K ka Hk) as Hc. pose proof (Av_pos (PK ka)) as HA.
  pose proof (YzF_upper (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (PE8K ka) u ltac:(lia) Hc Hu) as HU.
  pose proof (Br_le ka Hk) as HB.
  set (t := reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) in *.
  assert (Ht0 : 0 <= t) by (unfold t; rewrite !reOf_val; lia).
  assert (E5 : 4 ^ Z.of_nat (2 * S (PK ka) + 2) = 256 * (4 ^ Z.of_nat (PK ka) * 4 ^ Z.of_nat (PK ka))).
  { replace (Z.of_nat (2 * S (PK ka) + 2)) with (4 + (Z.of_nat (PK ka) + Z.of_nat (PK ka))) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity. }
  rewrite E5. set (a := 4 ^ Z.of_nat (PK ka)) in *.
  assert (Ha : 1 <= a) by (unfold a; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia) ltac:(lia)); lia).
  assert (H4 : 15*(4 * t) + 240 <= 352*a) by lia.
  assert (Hat : a * (15*(4 * t) + 240) <= a * (352*a)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (a * (15*(4*t)+240)) with (15*(a*(4*t))+240*a) in Hat by ring. replace (a*(352*a)) with (352*(a*a)) in Hat by ring.
  replace (128 * a * t) with (32 * (a * (4 * t))) in HU by ring.
  lia.
Qed.
Theorem edge_test ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 15*(D0K ka + 4*remT ka (i+6) (S (S j)))<=352*m4K ka ->
 Z.of_nat w=cycleGap ka i j ->
 childWide ka (i+6) (S (S j)) w.
Proof.
 intros K J V C H W. unfold cycleGap in W.
 assert (E:expOK i j) by (unfold expOK,valOKh in *;lia).
 destruct (remT_range ka K i j J E C) as (U & _).
 set (x:=remT ka i j) in *.
 assert (T:0<=x) by lia.
 set (cr:=crK ka).
 assert (A:remT ka (i+2) (S j)=reOf cr x) by (symmetry;apply (remT_re ka K i j J E)).
 assert (B:remT ka (i+4) (S j)=reOf cr (256*x+cr)).
 { replace (i+4)%nat with (i+2+2)%nat by lia. unfold cr,x.
   rewrite (remT_f ka K i j J E). symmetry. apply (remT_re ka K);[exact J|unfold expOK in *;lia]. }
 assert (L:remT ka (i+6) (S (S j))=reOf cr (remT ka (i+4) (S j))).
 { replace (i+6)%nat with (i+4+2)%nat by (clear;lia).
   symmetry. apply (remT_re ka K);[lia|unfold expOK in *;lia]. }
 assert (Y:childTest ka (i+6) (S (S j)) w=YzFK ka x).
 { unfold childTest. rewrite W,L,B,A. reflexivity. }
 rewrite L,B in H.
 unfold childWide. cbv zeta. rewrite Y.
 pose proof (Yz0_K ka K x T) as N0.
 split;[exact N0|]. split;[exact (expanded_edge ka K x T H)|].
 rewrite <-Y. unfold childTest. rewrite W,L.
 apply (yz1_win ka K).
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - rewrite <-Y in N0. unfold childTest in N0. rewrite W,L in N0. exact N0.
Qed.
Definition carryWide ka i t :=
 baseGates ka i t /\ childWide ka (i+6) (S (S (2+t))) (produced ka i t).
Lemma edge_gates ka i t :
 (3<=ka)%nat -> baseGates ka i t ->
 15*(12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t)))<=352*4^Z.of_nat (PK ka) ->
 carryWide ka i t.
Proof.
 intros K A D. split;[exact A|].
 destruct A as (((_ & C) & V & _) & (M & _) & H).
 exact (edge_test ka i (2+t) _ K ltac:(lia) V C D (computed_gap ka i t K M H)).
Qed.
Theorem child_wide_equations ka i j w rho m :
 (3<=ka)%nat -> (4100<=w)%nat -> paidLow ka i j rho m -> childWide ka i j w ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H (A & B & V) P. pose proof (input_equations _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 destruct (debB_spec _ (debB_cK ka K)) as (Yd & Ed & EY).
 assert (E0:Z.of_N (Z.to_N (childTest ka i j w))=(psi (FE (S P) tE) rho-Z.of_N (N.of_nat (w-4))+(4*Z.of_nat (S P)+8))%Z).
 { rewrite Z2N.id by exact A. unfold evenF in U. rewrite X in U. fold P in U. rewrite U.
   assert (Z1:Z.of_nat (S P)=Z.of_nat (2*S (PK ka)+2)) by (rewrite <-Y,X;reflexivity). rewrite Z1. unfold childTest,psiIn. lia. }
 apply (lin3e28_cert.cert_numC_sharp P rho _ _ Yd (Z.to_N (childTest ka i j w)) (ka+4) (ka+4) 0).
 - unfold P,childWidth,PK. lia.
 - assert (SP:sizeM ka=S P) by exact X. rewrite SP in I. clear - I P W;lia.
 - lia.
 - exact Ed.
 - exact EY.
 - exact E0.
 - assert (SP:(S P=2*S (PK ka)+2)%nat) by (rewrite <-Y,X;reflexivity). rewrite SP. apply N2Z.inj_lt.
   rewrite !N2Z.inj_mul,Z2N.id by exact A. rewrite N2Z.inj_pow,nat_N_Z. exact B.
 - assert (SP:(S P=2*S (PK ka)+2)%nat) by (rewrite <-Y,X;reflexivity). rewrite SP. exact V.
Qed.
Theorem carry_wide_equations ka i j w rho m g l Xs r :
 (3<=ka)%nat -> (4100<=w)%nat -> paidLow ka i j rho m ->
 childWide ka i j w -> ccUK ka<=Z.of_nat g ->
 (0<signedM ka i j w) /\
 exists s n, childNumbers ka i j w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G.
 destruct (child_wide_equations _ _ _ _ _ _ K W M A) as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ K);destruct A as (H & _);lia|].
 exists s,(inc+m)%N. split.
 - exact (value_equations _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
Lemma merge_gain_floor k : (3<=k)%nat -> 0<=OGK k.
Proof.
 intro K. pose proof (regP k K) as R. rewrite <-(lin3e42_fast.OGf_eq (PK k) (lin3e42_fast.regA_PL k 0 K)).
 unfold lin3e42_fast.OGf,lin3e42_fast.PEf,lin3e42_fast.KRf,lin3e42_fast.Cwf,lin3e42_fast.Lz,lin3e42_fast.cKf.
 pose proof (lin3e38_sz.A_big _ R) as B. pose proof (lin3e38_sz.L_A _ R) as L. pose proof (lin3e38_sz.n_A _ R) as N.
 set (A:=4^Z.of_nat (PK k)) in *. set (l:=Z.of_N (LpN (PK k))) in *.
 assert (E1:4*4^Z.of_nat (2*S (PK k)-3)=A*A).
 { unfold A. change 4 with (4^1) at 1. rewrite <-!Z.pow_add_r by lia. f_equal. pose proof (proj1 R). lia. }
 assert (E2:16^Z.of_nat (S (PK k))=16*(A*A)).
 { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. replace (16^Z.of_nat (PK k)) with (A*A) by (unfold A;rewrite <-Z.pow_mul_l;reflexivity). reflexivity. }
 assert (E3:4^Z.of_nat (S (PK k))=4*A) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 rewrite E2,E3.
 set (c:=(8*(16*(A*A))-30*(4*A)-8)/15).
 assert (C:128*(A*A)-120*A-24<=15*c) by (unfold c;pose proof (Z.mod_pos_bound (8*(16*(A*A))-30*(4*A)-8) 15 ltac:(clear;lia));pose proof (Z.div_mod (8*(16*(A*A))-30*(4*A)-8) 15 ltac:(clear - A H;lia));(clear - A H;lia)).
 clearbody c l A. clear E2 E3 R K.
 set (b:=4^Z.of_nat (2*S (PK k)-3)) in *.
 replace (Z.of_nat (2*S (PK k)+2)) with (2*Z.of_nat (PK k)+4) by lia.
 pose proof (Nat2Z.is_nonneg (PK k)) as Nn. clearbody b. generalize dependent (Z.of_nat (PK k)). intros n N Nn.
 assert (P:1000000*A<=A*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Pn:0<=A*n) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Al:3*(A*l)=4*(A*A)-A) by (replace (3*(A*l)) with (A*(3*l)) by ring;rewrite L;ring).
 replace (A*(24*l-9*n-4+(-12*l-3*n-16))) with (12*(A*l)-12*(A*n)-20*A) by ring.
 lia.
Qed.
End lin3xs8_carry.

Module lin3xs8_full.
(* the full fourth merge whose merged register climbs over the older word, for every crossing ratio above 75/11. *)
Import lin3r_rules lin3b1_jump lin3r13_psi lin3r19_jump lin3t_round lin3e34_tr lin3e115_p10 lin3e222_pair lin3e702_fund lin3e213_contact lin3e35_kap
 lin3e212_merge lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert
 lin3e16_child lin3e20_carry lin3e27_law lin3e222_guard lin3e222_child lin3e222_values lin3e702_merge lin3e703_carry lin3e703_open lin3e703_bound
 lin3e37_lean lin3e92_inv lin3e94_reg lin3e83_law lin3e92_crossz lin3e26_step lin3e35_hcr lin3e36_yz lin3e32_scal lin3e224_balance lin3e713_pol
 lin3e713_cap lin3e713_outer lin3e38_sz lin3e38_l1c lin3e224_guard lin3e213_train lin3e214_end lin3e223_token lin3e223_place lin3e223_return
 lin3e223_cycle lin3e223_eight lin3e224_rear lin3e703_balance lin3e221_blocks lin3e221_full lin3e701_range lin3v04_base lin3e448_cross lin3e699_pin
 lin3e93_sweep lin3e9_unit lin3xs8_carry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition mergeFull k i t :=
 fourthFailure k i t /\ valOKh k (i+6) (2+S (S t)) /\ 15*deficit k (i+6) (2+S (S t))<=352*4^Z.of_nat (PK k).
Lemma full_input k i t : (3<=k)%nat -> mergeFull k i t -> carryWide k i t.
Proof. intros K ((A & B & C & _) & V & D). exact (edge_gates k i t K (conj A (conj B C)) D). Qed.
Lemma token_value ka i j w s m : childNumbers ka i j w s m ->
 15*(Z.of_N (bigToken s m)-6)=childPsi15 ka i j w+5*childMass3 ka i j w.
Proof. intros (S1 & E & M). unfold psi in E. unfold bigToken. clear - E M. lia. Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma token_floor ka i j w s m : (3<=ka)%nat -> 0<=remT ka i j ->
 childWide ka i j w -> childNumbers ka i j w s m ->
 9*4^Z.of_nat (PK ka)+20<=Z.of_N (bigToken s m).
Proof.
 intros K X0 (_ & B & _) N. pose proof (token_value _ _ _ _ _ _ N) as V. clear N.
 pose proof (merge_gain_floor ka K) as Og. pose proof (regP ka K) as R.
 pose proof (lin3e38_sz.A_big _ R) as Ab. pose proof (lin3e38_sz.n_A _ R) as Nb.
 unfold childPsi15,CD in V. fold (childWidth ka) in V. unfold childMass3,gainM in V. unfold childTest in B. unfold psiIn in V.
 unfold FF in V.
 assert (E1:4^Z.of_nat (2*S (PK ka)+2)=256*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { replace (Z.of_nat (2*S (PK ka)+2)) with (4+(Z.of_nat (PK ka)+Z.of_nat (PK ka))) by lia. rewrite !Z.pow_add_r by (clear; lia). reflexivity. }
 assert (E2:4^Z.of_nat (childWidth ka+2)=1024*(4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))).
 { unfold childWidth. replace (Z.of_nat (2*PK ka+3+2)) with (5+(Z.of_nat (PK ka)+Z.of_nat (PK ka))) by lia. rewrite !Z.pow_add_r by (clear; lia). reflexivity. }
 rewrite E1 in B. change (lin3e16_child.FF (2*PK ka+3)) with (4^Z.of_nat (childWidth ka+2)) in V. rewrite !E2 in V. replace (Z.of_nat (childWidth ka)) with (2*Z.of_nat (PK ka)+3) in V by (unfold childWidth;lia).
 replace (Z.of_nat (2*PK ka+3)) with (2*Z.of_nat (PK ka)+3) in V by (clear; lia).
 replace (Z.of_nat (2*S (PK ka)+2)) with (2*Z.of_nat (PK ka)+4) in * by lia.
 assert (Gx:0<=(128*4^Z.of_nat (PK ka)+1)*remT ka i j) by (apply Z.mul_nonneg_nonneg;(first [clear - Ab V X0; lia | clear - Ab V; lia | clear - X0; lia | lia])).
 assert (Ed:forall g o, g+o-3-(AvK ka*remT ka i j+PEK ka)+(Z.of_nat w-4)=g+o-3-(AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4))) by (intros;ring).
 rewrite Ed in V. clear Ed.
 revert V B Ab Nb Og Gx. generalize ((128*4^Z.of_nat (PK ka)+1)*remT ka i j) as gx.
 generalize (AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4)) as D. 
 generalize (OGK ka) as og.
 generalize (Z.of_N (bigToken s m)) as X. generalize (4^Z.of_nat (PK ka)) as A. generalize (Z.of_nat (PK ka)) as n.
 clear. intros n A X og D gx V B Ab Nb Og Gx.
 assert (Q:1000000*A<=A*A) by (apply Z.mul_le_mono_nonneg_r;lia).
 set (a:=256*(A*A)) in *. assert (Ea:1024*(A*A)=4*a) by (unfold a;ring). rewrite Ea in V. 
 set (Y:=D+(4*(2*n+4)+8)) in *.
 assert (Dy:D=Y-(4*(2*n+4)+8)) by (unfold Y;ring).
 assert (Py:a*(15*Y)<=a*(44*a-1)) by (apply Z.mul_le_mono_nonneg_l;unfold a in *;lia).
 replace (a*(15*Y)) with (15*(a*Y)) in Py by ring. replace (a*(44*a-1)) with (44*(a*a)-a) in Py by ring.
 rewrite Dy in V. clear Dy. clearbody Y.
 assert (V2:15*(X-6)=352*(a*a)-120*(a*Y)-120*(2*n+3)-367-120+5*(3*(gx+og-3-Y+4*(2*n+4)+8)+8*a+12*(2*n+3)+55)) by (rewrite V;ring).
 clear V. unfold a in *. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
End lin3xs8_full.

Module lin3xs8_cap.
(* ascent, price ceiling and exact gap of the full fourth merge for every crossing ratio above 75/11. *)
Import lin3r_rules lin3e221_blocks lin3e223_place lin3e224_rear lin3e92_inv lin3e222_child lin3e222_pair lin3e448_cross lin3e699_pin lin3e222_guard
 lin3e220_choice lin3e702_fund lin3e703_open lin3e703_carry lin3e35_kap lin3e213_train lin3e38_cyc lin3e713_pol lin3e713_cap lin3e224_balance
 lin3e37_lean lin3e224_guard lin3e38_sz lin3e38_l1c lin3e27_law lin3e93_sweep lin3e713_outer lin3v04_base lin3e701_range lin3xs8_carry lin3xs8_full
 lin3e36_yz lin3e35_hcr lin3e26_step lin3e32_scal.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma enough_gap6 A p x og d :
 1000000<=A -> 0<=p<=A -> x<=6*A -> og<=1024*(A*A) ->
 0<=d+(4*(2*(p+1)+2)+8) ->
 let F:=1024*(A*A) in
 let CD:=22*F^2-120*(2*p+3+3)*(F+1)-127 in
 let M:=3*((128*A+1)*x+og-3-d)+2*F+12*(2*p+3)+55 in
 CD-30*F*d+5*M+60<=15*(64*(65536*A^4)).
Proof.
 intros H P X B D F C M.
 assert (AA:A<=A*A) by nia.
 assert (L:(128*A+1)*x<=(128*A+1)*(6*A)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (G:M<=8000*(A*A)) by (unfold M,F;(clear - AA B D F H L P; nia)).
 assert (V:0<=F) by (unfold F;lia).
 assert (W:C<=22*F^2) by (unfold C;(clear - AA B D F G H L M P V X; nia)).
 assert (U:-30*F*d<=30*F*F).
 { replace (-30*F*d) with (30*F*(-d)) by ring. apply Z.mul_le_mono_nonneg_l;unfold F;lia. }
 assert (Y:A*A<=F*F) by (unfold F;(clear - AA C D F H P U V W; nia)).
 replace (15*(64*(65536*A^4))) with (60*(F*F)) by (unfold F;ring).
 (clear - AA B C D F G H L M P U V W Y; nia).
Qed.
Lemma input_delta_w k i t :
 (3<=k)%nat -> carryWide k i t ->
 0<=deltaIn k (remT k i (2+t))+PE8K k.
Proof.
 intros K [H [Y _]].
 destruct (base_rem k i t K H) as (B & C & D).
 destruct H as (_ & (T & _) & U).
 pose proof (computed_gap k i t K T U) as W. unfold cycleGap in W.
 unfold childTest in Y. rewrite W,B,C,D in Y. exact Y.
Qed.
Theorem full_ascend k i t l r g :
 (3<=k)%nat -> mergeFull k i t -> p4 (upperP k)<=2*Z.of_nat (afterChild k g) ->
 arrival_data k (i+6) (S (S t)) ->
 let w:=produced k i t in let y:=S (S t) in
 0<signedM k (i+6) (2+y) w /\
 exists s m, carryData k i t s m /\
 before_merge k (i+6) y w l (olderGap k g r) -[tm]->+
 ascent k l (blocks k (i+6) y) s m g r.
Proof.
 intros K H G Data w y.
 pose proof (proj2 (full_input k i t K H)) as C.
 destruct H as (A & V & D).
 pose proof (lin3e702_fund.fourth_length k i t K A) as W.
 assert (O:ccUK k<=Z.of_nat g).
 { pose proof (four_pos (upperP k)). unfold afterChild,childWidth in G. lia. }
 destruct (base_merge k (i+6) y K V Data ltac:(change (2+y)%nat with (2+S (S t))%nat;exact D)
   l w (olderGap k g r) W) as (u & x & P1 & P2 & P3 & _ & R1).
 destruct (carry_wide_equations k (i+6) (2+y) w u x g l (blocks k (i+6) y) r K W
   (conj P1 (conj P2 P3)) C O) as (Pos & s & m & T & R2).
 split;[exact Pos|]. exists s,m. exact (conj T (progress_trans _ _ _ _ R1 R2)).
Qed.
Theorem full_ceiling k i t :
 (3<=k)%nat -> mergeFull k i t ->
 let x:=remT k i (2+t) in
 outputPsi k x+5*outputMass k x+60<=15*(64*p4 (upperP k)).
Proof.
 intros K H x. pose proof (full_input k i t K H) as C.
 pose proof (input_delta_w _ _ _ K C) as D.
 pose proof (proj2 (proj2 (base_rem k i t K (proj1 C)))) as M.
 destruct H as (_ & _ & F). unfold deficit in F.
 change (S (S (2+t))) with (2+S (S t))%nat in M. rewrite M in F.
 unfold outputPsi,outputMass,CD.
 rewrite p4_eq,raised_power,(FF_A k K).
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) by lia.
 apply enough_gap6.
 - exact (lin3e38_sz.A_big _ (regP k K)).
 - pose proof (n_A _ (regP k K)). lia.
 - unfold x. lia.
 - exact (merge_cap k K).
 - fold x in D. lia.
Qed.
Lemma child_rem_nonneg ka i t : (3<=ka)%nat -> baseGates ka i t -> 0<=remT ka (i+6) (S (S (2+t))).
Proof.
 intros K H. pose proof (base_rem _ _ _ K H) as (_ & _ & D). cbv zeta in D. rewrite D.
 destruct H as (((_ & C) & V & _) & _).
 assert (E:expOK i (2+t)) by (unfold expOK,valOKh in *;lia).
 destruct (remT_range ka K i (2+t) ltac:(lia) E C) as (U & _).
 pose proof (hcr0_K ka K) as Cr. unfold childR,placeR,fullR. lia.
Qed.
Theorem full_cap k i t s m :
 (3<=k)%nat -> mergeFull k i t -> carryData k i t s m ->
 (L6K k<=bigToken s m-2)%N /\ Z.of_N (bigToken s m-2)<=64*p4 (upperP k).
Proof.
 intros K H C. pose proof (full_input k i t K H) as G.
 pose proof (full_ceiling k i t K H) as X. cbv zeta in X.
 pose proof (child_rem_nonneg _ _ _ K (proj1 G)) as R0.
 pose proof (token_floor _ _ _ _ _ _ K R0 (proj2 G) C) as F.
 pose proof (token_value _ _ _ _ _ _ C) as V.
 destruct (base_child _ _ _ K (proj1 G)) as (P & M). rewrite P,M in V.
 split.
 - rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e17_law.LpN_Z (PK k)) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia. pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
 - assert (Q:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia). pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia.
Qed.
End lin3xs8_cap.

Module lin3xs8_band.
(* the MergeFour stop for crossing ratios from 75/11 to 160. *)
Import lin3e223_place lin3e92_inv lin3e710_exact lin3e83_law lin3e308_gate lin3e308_test lin3e308_factor lin3e525_relay lin3e699_bound lin3e699_space
 lin3e224_class lin3e699_guard lin3e699_pin lin3x07_fcap lin3e93_sweep lin3xs8_full lin3xs8_cap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fullFour k q := let x:=1021*256*1021*measured k q in 75*x<11*2^pK k /\ 2^pK k<=160*x.
Lemma full_multiplier k q : fullFour k q -> fourthBand k q.
Proof. unfold fullFour,fourthBand. cbv zeta. lia. Qed.
Lemma full_stop k q : fullFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 unfold fullFour,lin3e787_stop.chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Lemma full_arith a Y D : (1024<=a -> 0<=Y -> 75*Y<11*a -> 3*D<=7680*(a*a*a*Y)+384*(a*a*Y) -> 15*D<=352*(16*(a*a*a*a)))%Z.
Proof.
 intros A Y0 H E.
 assert (P2:(0<=a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:(0<=a*a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H1:(a*a*a*(75*Y)<=a*a*a*(11*a-1))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:(a*a*(75*Y)<=a*a*(11*a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:(a*a*a*1024<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 replace (a*a*a*(75*Y))%Z with (75*(a*a*a*Y))%Z in H1 by ring. replace (a*a*(75*Y))%Z with (75*(a*a*Y))%Z in H2 by ring.
 replace (a*a*a*(11*a-1))%Z with (11*(a*a*a*a)-a*a*a)%Z in H1 by ring. replace (a*a*(11*a))%Z with (11*(a*a*a))%Z in H2 by ring.
 revert E H1 H2 H3 P3. generalize (a*a*a*Y)%Z,(a*a*Y)%Z,(a*a*a*a)%Z,(a*a*a)%Z. clear. intros. lia.
Qed.
Theorem chooses_full k q : (6<=k)%nat -> fullFour k q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q K (full_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A (i+6)%nat (S (S t)) ltac:(clear;lia)) as V.
 split;[exact (fourth_break k q K (full_multiplier _ _ H))|]. split;[exact V|].
 destruct (four_amounts k i t ltac:(clear -K;lia) A) as (_ & _ & D & _).
 assert (U:amount k i t=measured k q) by apply meter_formula. rewrite U in D.
 pose proof (lin3e92_inv.valOKh_exp k ltac:(clear - K;lia) _ _ V) as Ex.
 assert (P0:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) ltac:(clear - K;lia) ltac:(clear;lia) Ex) as (z & Z0 & Uz & H3 & ->).
 unfold amount in D. rewrite Z0 in D.
 pose proof (proj1 (lin3e134_tok.A_big k ltac:(clear - K;lia))) as Ab.
 pose proof (lin3e134_tok.u_le k ltac:(clear - K;lia)) as Ul.
 apply (full_arith (2^pK k) (5*z+2)).
 - clear - Ab. lia.
 - clear - Uz. lia.
 - rewrite D. unfold fullFour in H. cbv zeta in H. clear - H. lia.
 - rewrite H3. pose proof (Z.mul_nonneg_nonneg (2^pK k) (5*z+2) ltac:(clear - P0;lia) ltac:(clear - Uz;lia)) as Q1.
   clear - Q1 Ul Uz P0. lia.
Qed.
Theorem fullcap k q :
 (3<=k)%nat -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 Z.of_N (externalGap k q)<=64*p4 (upperP k).
Proof.
 intros K H.
 pose proof (full_ceiling k _ _ K H) as X. cbv zeta in X.
 replace (20+8*(q+2))%nat with (20+8*S q+8)%nat in X by lia.
 replace (3+2*(q+2))%nat with (S (S (3+2*S q))) in X by lia.
 unfold externalGap. fold (tokenPrice k q) in X.
 set (T:=tokenPrice k q) in *.
 assert (P:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (Dv:T/15<=64*p4 (upperP k)-4) by (apply Z.div_le_upper_bound;lia).
 assert (Mx:Z.of_N (Z.to_N (4+T/15))<=Z.max 0 (4+T/15)) by (destruct (4+T/15);cbn;lia).
 lia.
Qed.
End lin3xs8_band.

Module lin3xs8_series.
Import List lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space
 lin3e92_crossz lin3f01_enter lin3e478_moves lin3e705_end lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3x07_fcap lin3e705_gate
 lin3e308_gate lin3f01_site lin3xs8_full.
Local Open Scope nat_scope.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem full_series n q g :
 let k:=level n in let m:=S n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 mergeFull k (20+8*(q+2)) (3+2*(q+2)) -> (L6K k<=g)%N ->
 seriesW k g (tailWait q) (tailSeed m+1) (turnsLeft m (tailPairs q))
   (trlO k (i0K k+(tailBase k q-2)) (tailWait q) g [] (plan k (tailOffset m) (turnsLeft m (tailPairs q)-1))) /\
 1<=tailWait q /\ 2*tailWait q+2*turnsLeft m (tailPairs q)<=cntA m false+2 /\
 1<=turnsLeft m (tailPairs q) /\
 4<=tailBase k q /\ firstIndex false (tailPairs q)=i0K k+tailBase k q /\ 2*tailPairs q+4<=cntA m false.
Proof. intros k m Room Count (Lift & V & _). exact (lin3zg_series.fourth_series n q g Room Count Lift V). Qed.
End lin3xs8_series.

Module lin3xs8_enter.
(* The full MergeFour merge on the pinch: the pass from the site to the next level's shape (full_pinch_pass). *)
Import List lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e36_res lin3e35_kap lin3e96_ind lin3e478_moves lin3e331_unit
 lin3e707_train lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op
 lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res
 lin3e758_meter lin3i03_meter lin3i39_walk lin3e705_gate lin3e710_exact lin3f14_child lin3xs8_full lin3xs8_series.
Local Open Scope nat_scope.
Local Opaque lin3f01_enter.trailIndex headFits lin3e699_pin.measured.
Theorem full_pinch_pass n q Fb g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (tailPairs q) in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3xs8_full.mergeFull k (20+8*(q+2)) (3+2*(q+2)) -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) (tailPairs q) (tailBase k q) (tailWait q) g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+tailWait q /\
  64<=qe<=lin3e707_train.ceiling k /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev Two Room Room2 Lift U4 Pay Cap Start.
 destruct (lin3xs8_series.full_series n q g Room Room2 Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
 destruct (lin3zg_pinch.met_pinch n _ _ _ Fb g R src Ev Two (conj Ser (conj U1 (conj Sm (conj A4 (conj Xa N))))) U4 Pay Cap Start)
   as (dst & qe & c & Run & Eq & (Lo & Hi) & Rest).
 exists dst,qe,c. split;[exact Run|]. split;[exact Eq|]. split;[|exact Rest].
 split;[exact Lo|exact (Nat.le_trans _ _ _ (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (Nat.le_add_r _ _)) Hi)].
Qed.
End lin3xs8_enter.
