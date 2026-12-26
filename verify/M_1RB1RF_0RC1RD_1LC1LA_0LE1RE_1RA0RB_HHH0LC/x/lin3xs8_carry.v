From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e35_cst lin3e17_law lin3e42_fast lin3e38_lvk lin3e703_balance lin3e704_size lin3xs8_cert.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3r13_psi.
From L3 Require Import lin3r19_jump lin3t_round lin3e34_tr.
From L3 Require Import lin3e115_p10 lin3e222_pair lin3e702_fund lin3e701_range lin3e223_place lin3e213_contact lin3e35_kap lin3e212_merge lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e28_carry lin3e28_cert lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e16_child lin3e20_carry lin3e27_law lin3e222_guard lin3e222_child lin3e222_values lin3e702_merge lin3e703_carry lin3e703_open lin3e703_bound lin3e37_lean lin3e92_inv lin3e94_reg lin3e83_law lin3e92_crossz lin3e26_step lin3e35_hcr lin3e36_yz lin3e32_scal lin3e224_balance lin3e713_pol lin3e713_cap lin3e713_outer lin3e38_sz lin3e38_l1c lin3e224_guard lin3e213_train lin3e214_end lin3e223_token lin3e223_place lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_rear lin3e703_balance lin3e221_blocks lin3e221_full lin3e701_range lin3v04_base lin3e448_cross lin3e699_pin lin3e93_sweep lin3e9_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xs8: the climb of the merged register over the older word up to its true edge 15*Y < 44*4^(size) (crossing ratio 75/11).  Not a statement that the machine never halts. *)
Definition childWide ka i j w :=
 let Y:=childTest ka i j w in
 0<=Y /\ 15*Y<44*4^Z.of_nat (2*S (PK ka)+2) /\
 winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N Y mod 4^N.of_nat (S (ka+4)))=true.
Lemma child_wide ka i j w : childOK ka i j w -> childWide ka i j w.
Proof.
 intros (A & B & C). split;[exact A|]. split;[|exact C].
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S (PK ka)+2)) ltac:(lia) ltac:(lia)). lia.
Qed.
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
(* PART2 *)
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
 { replace (i+6)%nat with (i+4+2)%nat by lia.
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
Lemma carry_wide ka i t : carryGates ka i t -> carryWide ka i t.
Proof. intros [A B]. exact (conj A (child_wide _ _ _ _ B)). Qed.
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
 apply (lin3xs8_cert.cert_numC_sharp P rho _ _ Yd (Z.to_N (childTest ka i j w)) (ka+4) (ka+4) 0).
 - unfold P,childWidth,PK. lia.
 - assert (SP:sizeM ka=S P) by exact X. rewrite SP in I. lia.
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
 assert (C:128*(A*A)-120*A-24<=15*c) by (unfold c;pose proof (Z.mod_pos_bound (8*(16*(A*A))-30*(4*A)-8) 15 ltac:(lia));pose proof (Z.div_mod (8*(16*(A*A))-30*(4*A)-8) 15 ltac:(lia));lia).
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
