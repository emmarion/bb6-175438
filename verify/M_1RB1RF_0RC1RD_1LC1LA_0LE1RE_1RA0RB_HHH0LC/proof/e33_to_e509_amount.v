(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate e137_to_e293_walk e15_to_e17_bval e210_to_e690_price
 e21_to_e196_balance e26_to_e34_link e27_to_e38_up e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e40_to_e273_merge e424_to_e580_sound
 e485_to_e493_digits e508_to_e510_size e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
From L3 Require lin3e134_pat lin3e36_cyc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e33_l2.
Import lin3e9_inv.
Local Open Scope Z_scope.
Lemma to_N_mod Y h : 0 <= Y -> (Z.to_N Y mod 4 ^ N.of_nat (S h))%N = Z.to_N (Y mod mZ h).
Proof.
  intro HY. unfold mZ. rewrite Z2N.inj_mod by (try apply Z.pow_pos_nonneg; lia). f_equal.
  rewrite Z2N.inj_pow by lia. rewrite <- (nat_N_Z (S h)), N2Z.id. reflexivity.
Qed.
End lin3e33_l2.

Module lin3e115_p10.
Import lin3e35_kap lin3e35_hcr lin3e9_inv lin3e35_wok lin3e26_step Znumtheory Zpow_facts lin3e28_cert lin3e32_scal lin3e33_lean lin3e33_l2 lin3e37_winc
 lin3e37_lean.
Local Open Scope Z_scope.
Section P10.
Variable (ka:nat).
Hypothesis Hk : (3 <= ka)%nat.
Notation P := (PK ka).
Notation cr := (crK ka).
Let HP : (1 <= P)%nat. Proof. unfold PK. lia. Qed.
Local Opaque Z.of_nat N.of_nat Z.to_N lin3e9_inv.mZ.
Lemma yz1_win (rb rc : Z) : rb mod mZ (hK ka) = clK ka -> rc mod mZ (hK ka) = clK ka ->
  let Yz := AvK ka * reOf cr rc + PEK ka - ((AvK ka + 1) * rb + OGK ka - 4 - KKv ka + 4 * rc - UKKv ka - 4) + PE8K ka in
  0 <= Yz ->
  winC (2 * S P + 2) (ka + 4) (ka + 4) 0 (Z.to_N Yz mod 4 ^ N.of_nat (S (ka + 4))) = true.
Proof.
  intros Hb Hc Yz HY0.
  pose proof (res_K ka Hk) as Hres. pose proof (mZ_pos (hK ka)) as HM.
  assert (Hcc : clK ka mod mZ (hK ka) = clK ka) by (rewrite <- Hb; apply Z.mod_mod; lia).
  pose proof (class_re (hK ka) (clK ka) cr Hres _ Hcc) as Hb0.
  assert (Hc1 : (256 * clK ka + cr) mod mZ (hK ka) = clK ka).
  { replace (256 * clK ka + cr) with (clK ka + (cr + 255 * clK ka)) by ring.
    rewrite Z.add_mod by lia. rewrite Hres, Z.add_0_r, Z.mod_mod by lia. exact Hcc. }
  pose proof (class_re (hK ka) (clK ka) cr Hres _ Hc1) as Hc0.
  set (rb0 := reOf cr (clK ka)) in *. set (rc0 := reOf cr (256 * clK ka + cr)) in *.
  destruct (mj_mZ ka Hk) as [w Ew].
  set (m := 4 ^ Z.of_nat (S (ka + 4))) in *.
  assert (D1 : exists t, rb - rb0 = t * m).
  { exists ((rb / mZ (hK ka) - rb0 / mZ (hK ka)) * w).
    pose proof (Z.div_mod rb (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E1. pose proof (Z.div_mod rb0 (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E2.
    rewrite Hb in E1. rewrite Hb0 in E2. rewrite Ew in E1 at 1. rewrite Ew in E2 at 1.
    revert E1 E2. generalize (rb / mZ (hK ka)), (rb0 / mZ (hK ka)). intros. (clear - E1 E2 Ew HM Hb Hb0 Hk m rb0 rc0; nia). }
  assert (D2 : exists t, rc - rc0 = t * m).
  { exists ((rc / mZ (hK ka) - rc0 / mZ (hK ka)) * w).
    pose proof (Z.div_mod rc (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E1. pose proof (Z.div_mod rc0 (mZ (hK ka)) ltac:((clear - HM rb0 rc0; lia))) as E2.
    rewrite Hc in E1. rewrite Hc0 in E2. rewrite Ew in E1 at 1. rewrite Ew in E2 at 1.
    revert E1 E2. generalize (rc / mZ (hK ka)), (rc0 / mZ (hK ka)). intros. (clear - E1 E2 Ew HM Hc Hc0 Hk m rb0 rc0; nia). }
  destruct D1 as [t1 D1]. destruct D2 as [t2 D2].
  assert (EQ : Yz = YzFK ka (clK ka) + (AvK ka * 1021 * t2 - (AvK ka + 1) * t1 - 4 * t2) * m).
  { unfold Yz, YzF. fold rb0 rc0. rewrite !reOf_val.
    replace rb with (rb0 + t1 * m) by (clear - D1 HM Hk m rb0 rc0; lia). replace rc with (rc0 + t2 * m) by (clear - D2 HM Hk m rb0 rc0; lia). ring. }
  rewrite (to_N_mod _ (ka + 4) HY0). change (mZ (ka + 4)) with m.
  rewrite EQ, Z_mod_plus_full. exact (winC_K ka Hk).
Qed.
Local Transparent Z.of_nat N.of_nat Z.to_N lin3e9_inv.mZ.
End P10.
End lin3e115_p10.

Module lin3e222_guard.
Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e220_choice lin3e28_cert lin3e38_l1c.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childTest ka i j w :=
 AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4)+PE8K ka.
Definition childOK ka i j w :=
 let Y:=childTest ka i j w in
 0<=Y /\ 2*Y<=m5K ka /\
 winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N Y mod 4^N.of_nat (S (ka+4)))=true.
Definition childWidth ka := (2*PK ka+3)%nat.
Lemma width_eq ka :
 sizeM ka=S (childWidth ka) /\ sizeM ka=(2*S (PK ka)+2)%nat.
Proof. unfold sizeM,PEof,childWidth. lia. Qed.
Lemma child_short ka i j w : (3<=ka)%nat ->
 signedM ka i j w=childTest ka i j w+6*Z.of_nat (PK ka)+12.
Proof.
 intro K. unfold signedM,billM,childTest,lin3e212_merge.debit.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)),(psiE0_K ka K). lia.
Qed.
Definition cycleGap ka i j :=
 (AvK ka+1)*remT ka (i+2) (S j)+OGK ka-4-KKv ka+
   4*remT ka (i+4) (S j)-UKKv ka.
End lin3e222_guard.

Module lin3e222_child.
Import lin3e20_carry lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e213_train
 lin3e35_kap lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_inv lin3e220_merge lin3m2_ahalf lin3e28_cert lin3e38_l1c lin3e38_cyc
 lin3e36_deb lin3m3_child lin3e19_cert lin3e27_law lin3e36_cyc lin3e222_guard lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition psiIn ka i j := AvK ka*remT ka i j+PEK ka.
Lemma input_value ka i j rho m :
 paidM ka i j rho m -> psi (evenF (sizeM ka)) rho=psiIn ka i j.
Proof.
 intros (J & D & _).
 assert (A:(rho<=maxSN (evenF (sizeM ka)))%N)
    by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 pose proof (used_psi (evenF (sizeM ka)) rho rho (or_introl eq_refl) A (N.le_refl _)) as P.
 rewrite N.sub_diag in P. unfold demand,billM,lin3e212_merge.debit,psiIn,evenF,sizeM in *. lia.
Qed.
Lemma child_edge ka Y : 0<=Y -> 2*Y<=m5K ka -> 15*Y<44*4^Z.of_nat (2*S (PK ka)+2).
Proof.
 intros L H. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S (PK ka)+2)) ltac:(lia) ltac:(lia)).
 lia.
Qed.
Theorem build_child ka i j w rho m k0 u k :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m ->
 let Y:=childTest ka i j w in
 0<=Y -> 15*Y<44*4^Z.of_nat (2*S (PK ka)+2) ->
 winC (2*S (PK ka)+2) k0 u k (Z.to_N Y mod 4^N.of_nat (S u))=true ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H y A B V P. unfold y in *. pose proof (input_value _ _ _ _ _ H) as U.
 destruct H as (I & _). pose proof (width_eq ka) as (X & Y).
 assert (SP:(S P=2*S (PK ka)+2)%nat) by (rewrite <-Y,X;reflexivity).
 refine (lin3e580_sound.all_sharp P _ _ _ _ k0 u k (eq_sym SP) ltac:(unfold P,childWidth;lia) _ _ _ A B _).
 - rewrite <-Y. lia.
 - lia.
 - unfold evenF in U. rewrite Y in U. rewrite U. unfold childTest,psiIn. lia.
 - unfold lin3e580_sound.allGate,lin3e273_merge.gate. rewrite V. reflexivity.
Qed.
Definition above ka := (2*childWidth ka+3)%nat.
Definition afterChild ka g := Z.to_nat (Z.of_nat g-ccUK ka).
Definition ascent ka l Xs s n g r :=
 cfgR (ls l (btoks Xs)) (N.to_nat n) (enc (phiON (above ka) s))
   (tc t1 *> [S0]^^(afterChild ka g) *> r).
Lemma gap_child ka z g :
 (3<=ka)%nat -> (S (sizeM ka)<=z)%nat -> p4 z<=Z.of_nat g ->
 ccUK ka<=Z.of_nat g /\ Z.of_nat (afterChild ka g)=Z.of_nat g-ccUK ka /\
 p4 (sizeM ka)<=Z.of_nat (afterChild ka g).
Proof.
 intros K Q G. pose proof (compare_p4 _ _ Q) as E. rewrite fourS in E.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L. rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (ccU_K ka K) as H. fold (childWidth ka) in H.
 pose proof (four_pos (sizeM ka)).
 unfold afterChild. fold (childWidth ka). lia.
Qed.
Lemma climb_child ka rho m w g l Xs r ct s inc :
 let P:=childWidth ka in
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) ->
 ccUK ka<=Z.of_nat g ->
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s (inc+m)%N g r.
Proof.
 intros P C H.
 pose proof (carry_run _ _ m _ _ _ _ _ _ g (afterChild ka g) (ls l (btoks Xs)) r C (hu16_K ka)) as Run.
 rewrite Nat2N.id in Run. unfold mergedM,scene,evenF,ascent,above.
 rewrite (proj1 (width_eq ka)). apply Run.
 unfold afterChild,U16',P,childWidth in *. lia.
Qed.
End lin3e222_child.

Module lin3e222_values.
Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e213_contact lin3e35_kap lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc
 lin3m3_child lin3e19_cert lin3e16_child lin3e27_law lin3e222_guard lin3e222_child.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childPsi15 ka i j w :=
 CD (PK ka)-30*FF (childWidth ka)*(psiIn ka i j-(Z.of_nat w-4)).
Definition childMass3 ka i j w :=
 3*(gainM ka i j-3-psiIn ka i j+(Z.of_nat w-4))+
 2*FF (childWidth ka)+12*Z.of_nat (childWidth ka)+55.
Definition childNumbers ka i j w s n :=
 let F:=FO (above ka) tE in
 (s<=2*LpN (above ka))%N /\
 15*psi F s=childPsi15 ka i j w /\
 3*(Z.of_N n+Z.of_nat (cellsFN F s))=childMass3 ka i j w.
Lemma child_values ka i j w rho m ct s inc :
 (4100<=w)%nat -> paidM ka i j rho m ->
 let P:=childWidth ka in
 childChk P rho (N.of_nat (w-4)) ct=Some ((2*P+3)%nat,s,4%nat,inc,debc P) ->
 (s<=2*LpN (above ka))%N ->
 childNumbers ka i j w s (inc+m).
Proof.
 intros W M P C Y.
 pose proof (input_value _ _ _ _ _ M) as U.
 unfold evenF in U. rewrite (proj1 (width_eq ka)) in U. fold P in U.
 destruct M as (_ & _ & G).
 destruct (child_value P rho _ ct (above ka) s 4 inc _ C Y) as (_ & X & L).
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
Import lin3e28_cert.
Theorem carry_checked ka i j w rho m g l Xs r k0 u k :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m ->
 let Y:=childTest ka i j w in
 0<=Y -> 15*Y<44*4^Z.of_nat (2*S (PK ka)+2) ->
 winC (2*S (PK ka)+2) k0 u k (Z.to_N Y mod 4^N.of_nat (S u))=true -> ccUK ka<=Z.of_nat g ->
 (0<signedM ka i j w) /\
 exists s n, childNumbers ka i j w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M y A B V G.
 destruct (build_child _ _ _ _ _ _ k0 u k K W M A B V) as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ K);unfold y in A;lia|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
Theorem frozen_carry ka i j w rho m g l Xs r :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m ->
 childOK ka i j w -> ccUK ka<=Z.of_nat g ->
 (0<signedM ka i j w) /\
 exists s n, childNumbers ka i j w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M (A & B & V).
 exact (carry_checked _ _ _ _ _ _ _ _ _ _ (ka+4) (ka+4) 0 K W M A (child_edge ka _ A B) V).
Qed.
End lin3e222_values.

Module lin3e703_bound.
Import lin3e35_kap lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e115_p10 lin3e26_step lin3e35_hcr lin3e222_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem expanded_fifth ka (Hk:(3<=ka)%nat) u : 0 <= u -> D0K ka + 4 * reOf (crK ka) (reOf (crK ka) (256 * u + crK ka)) <= 20*m4K ka -> 2 * YzFK ka u <= m5K ka.
Proof.
  intros Hu Hb. pose proof (hcr0_K ka Hk) as Hc.
  pose proof (YzF_upper (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (PE8K ka) u ltac:(lia) Hc Hu) as HU.
  pose proof (Br_le ka Hk) as HB.
  set (t := reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) in *.
  assert (E5 : 4 ^ Z.of_nat (2 * S (PK ka) + 2) = 256 * (4 ^ Z.of_nat (PK ka) * 4 ^ Z.of_nat (PK ka))).
  { replace (Z.of_nat (2 * S (PK ka) + 2)) with (4 + (Z.of_nat (PK ka) + Z.of_nat (PK ka))) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity. }
  rewrite E5. set (a := 4 ^ Z.of_nat (PK ka)) in *.
  assert (Hat : a * (4 * t + 1) <= a * (20*a)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (a * (4*t+1)) with (a*(4*t)+a) in Hat by ring. replace (a*(20*a)) with (20*(a*a)) in Hat by ring.
  replace (128 * a * t) with (32 * (a * (4 * t))) in HU by ring. lia.
Qed.
Theorem test_core ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 Z.of_nat w=cycleGap ka i j ->
 exists x, 0<=x /\ remT ka (i+6) (S (S j))=reOf (crK ka) (reOf (crK ka) (256*x+crK ka)) /\
  childTest ka (i+6) (S (S j)) w=YzFK ka x /\ 0<=childTest ka (i+6) (S (S j)) w /\
  lin3e28_cert.winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N (childTest ka (i+6) (S (S j)) w) mod 4^N.of_nat (S (ka+4)))=true.
Proof.
 intros K J V C W. unfold cycleGap in W.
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
 pose proof (Yz0_K ka K x T) as N0.
 exists x. split;[exact T|]. split;[rewrite L,B;reflexivity|]. split;[exact Y|]. split;[rewrite Y;exact N0|].
 unfold childTest. rewrite W,L.
 apply (yz1_win ka K).
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - rewrite <-Y in N0. unfold childTest in N0. rewrite W,L in N0. exact N0.
Qed.
Theorem extended_test ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 D0K ka + 4*remT ka (i+6) (S (S j))<=20*m4K ka ->
 Z.of_nat w=cycleGap ka i j ->
 childOK ka (i+6) (S (S j)) w.
Proof.
 intros K J V C H W. destruct (test_core ka i j w K J V C W) as (x & T & L & Y & N0 & Win). rewrite L in H.
 split;[exact N0|]. split;[rewrite Y;exact (expanded_fifth ka K x T H)|exact Win].
Qed.
End lin3e703_bound.

Module lin3e480_prices.
Import Individual62 String lin3e36_res lin3e137_cnt lin3e83_law lin3e115_entry lin3e134_tok lin3e134_pat lin3e94_reg lin3e92_inv lin3e92_crossz.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma linear_price ka i j :
 (4<=ka)%nat -> (2<=j)%nat -> (i<=12*ka)%nat -> 0<=expZ i j ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I E.
 assert (K0:(3<=ka)%nat) by lia.
 assert (T:2*Z.of_nat ka+25+10*Z.of_nat (j-2)<=xiZ ka i j).
 { unfold xiZ. pose proof (pK_big ka ltac:(lia)). unfold expZ in E. lia. }
 assert (U:1<=uK ka) by (unfold uK;pose proof (pow4_lin ka);lia).
 pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) T) as L.
 rewrite !Z.pow_add_r,!Z.pow_mul_r in L by lia.
 change ((2^2)^Z.of_nat ka) with (uK ka) in L.
 change (2^25) with 33554432 in L.
 assert (C:0<cqK ka<=117*uK ka) by (unfold cqK;lia).
 assert (A:236640*cqK ka*1021^Z.of_nat (j-2)<2^xiZ ka i j).
 { eapply Z.lt_le_trans;[|exact L].
   eapply Z.lt_le_trans with (m:=uK ka*33554432*1021^Z.of_nat (j-2)).
   - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|lia].
   - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia]. }
 split.
 - apply (proj2 (cross_Y ka K0 i j J E)).
   pose proof (proj2 (band_small ka K0 i j E) A).
   pose proof (Yq_pos ka K0 i j J E). lia.
 - unfold bandR. apply Z.leb_le. apply (proj1 (bandT_rem ka K0 i j J E)).
   apply (proj2 (bandT_small ka K0 i j J E)).
   unfold bB. apply Z.ltb_lt. exact A.
Qed.
End lin3e480_prices.

Module lin3e492_band.
Import lin3e35_hcr lin3e92_inv lin3e115_entry lin3e222_guard lin3e37_lean lin3e480_prices lin3e26_step lin3e94_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cycle_bounds ka i j w :
 (4<=ka)%nat -> (2<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in 0<=y /\ 2*y<=m5K ka.
Proof.
 intros K0 J E I W.
 assert (K:(3<=ka)%nat) by lia.
 pose proof (proj1 (linear_price ka i j K0 J ltac:(lia) E)) as C.
 pose proof (proj2 (linear_price ka (i+6) (S (S j)) K0 ltac:(lia) I
    ltac:(unfold lin3e134_tok.expZ;unfold expOK in E;lia))) as H.
 unfold cycleGap in W.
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
 unfold bandR in H. apply Z.leb_le in H. rewrite L,B in H.
 cbv zeta. rewrite Y. split.
 - exact (Yz0_K ka K x T).
 - exact (Yz5_K ka K x T H).
Qed.
End lin3e492_band.

Module lin3e493_land.
Import lin3e35_kap lin3e115_entry lin3e92_crossz lin3e83_law lin3e92_inv lin3e9_unit lin3e9_inv lin3e35_wok lin3e480_prices.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma early_data ka i j :
 (4<=ka)%nat -> (2<=j)%nat -> (2*j+4<=i<=12*ka)%nat ->
 KR (PK ka)+6-3*remT ka i j=tokJ ka i j /\
 RangeZ (PK ka) (remT ka i j) /\ capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i j) by (unfold expOK;lia).
 destruct (linear_price ka i j K J (proj2 I) E) as [C B].
 pose proof (tok_div3 ka H i j J E). split;[lia|].
 exact (conj (remT_range ka H i j J E C) (conj C B)).
Qed.
Lemma enough_exponent ka i j : (2<=j)%nat -> (ka+4*j<2*i)%nat -> valOKh ka i j.
Proof. unfold valOKh,hK. destruct (Nat.odd ka);lia. Qed.
End lin3e493_land.

Module lin3e492_rem.
(* Either orientation of the low window follows from the same price. *)
Import lin3e9_unit lin3e35_kap lin3e35_hcr lin3e35_cst lin3e83_law lin3e92_crossz lin3e92_inv lin3e92_wok lin3e93_sweep lin3e482_price.
Local Open Scope Z_scope.
Lemma low_charge k i j w : (3<=k)%nat -> (2*w<=P0K k)%nat ->
  (2<=j)%nat -> expOK i j ->
  exists q, 15*(3*Z.of_nat (PK k)+4+remT k i j) =
    -(Yq k i j + 320*p4 k + 73) + p4 w*q.
Proof.
  intros K W J E. rewrite (p4_eq k).
  apply (lin3e134_tok.Price.digits k i j _ K J E).
  destruct (factor2 w (pK k) ltac:(unfold pK;lia)) as (q & H).
  exists q. rewrite <- p2_pow,H. ring.
Qed.

Lemma rem_digits k i j w : (3<=k)%nat -> (2*w<=P0K k)%nat ->
  (2<=j)%nat -> expOK i j ->
  exists z, 15*remT k i j = 107 - 1010*p4 k - Yq k i j + p4 w*z.
Proof.
  intros K W J E. destruct (low_charge k i j w K W J E) as (q & D).
  pose proof (pK_l k) as P. pose proof (uK_l k ltac:(lia)) as U.
  exists q. unfold pK,uK,PK in *. rewrite (p4_eq k) in *. lia.
Qed.

Lemma landing_digits k i j w : (3<=k)%nat -> (2*w<=P0K k)%nat ->
  (2<=j)%nat -> expOK i j ->
  exists z, 15*(AP (PK k)+1-remT k i j) = Yq k i j+320*p4 k-32+p4 w*z.
Proof.
  intros K W J E. destruct (low_charge k i j w K W J E) as (q & D).
  assert (B : (4^Z.of_nat w | 4^Z.of_nat (S (PK k))))
    by (apply pow_div92; unfold PK; lia).
  destruct B as [b B]. rewrite <- (p4_eq w) in B.
  pose proof (pow4_L (PK k)) as A. rewrite B in A.
  rewrite AP_K by exact K. exists (30*b-q). ring_simplify. lia.
Qed.
(* A nonnegative exponent 4i-6-8(j-2) is at least two, so the last
   base-four digit does not depend on the index or on a longer window. *)
Lemma rem_four ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 remT ka i j mod 4=1.
Proof.
 intros K J E.
 assert (B:(2*1<=P0K ka)%nat) by (pose proof (pK_big ka ltac:(lia));unfold pK in *;lia).
 destruct (rem_digits ka i j 1 K B J E) as [z D].
 unfold Yq in D. rewrite p2_pow in D.
 set (e:=4*Z.of_nat i-6-8*Z.of_nat (j-2)) in D.
 assert (A:2<=e) by (unfold e,expOK in *;lia).
 replace e with (2+(e-2)) in D by lia. rewrite Z.pow_add_r in D by lia.
 replace (p4 ka) with (4*p4 (ka-1)) in D by (rewrite <-lin3e213_train.fourS;f_equal;lia).
 change (p4 1) with 4 in D. change (2^2) with 4 in D. ring_simplify in D. lia.
Qed.
End lin3e492_rem.

Module lin3e493_match.
Import Individual62 Znumtheory lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e92_wok lin3e493_head lin3e493_slack lin3e36_res lin3e83_law lin3e92_crossz
 lin3e92_inv lin3e492_rem lin3e493_digits lin3e35_cst lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma token_low ka i j m q :
 (2<=j)%nat -> (i=m+2*j)%nat -> (4<=m)%nat -> (q<=11)%nat ->
 exists z,Yq ka i j=Z.of_N (coeff j)*p4 (2*m+2)+p4 (S (ka+q))*z.
Proof.
 intros J I M Q. unfold Yq,cqK,lin3e83_law.uK,coeff.
 rewrite p2_pow,N2Z.inj_mul,N2Z.inj_pow,nat_N_Z.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4.
 change (Z.of_N 8235072) with 8235072. change (Z.of_N 1021) with 1021.
 rewrite !p4_eq.
 assert (E:4^Z.of_nat (2*m+5)=64*4^Z.of_nat (2*m+2)).
 { change 64 with (4^3). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (A:(4^Z.of_nat (S (ka+q)) | 4^(Z.of_nat ka+Z.of_nat (2*m+5)))) by (apply pow_div92;lia).
 rewrite Z.pow_add_r in A by lia. destruct A as [v V].
 exists (44370*1021^Z.of_nat (j-2)*v).
 rewrite E in V |- *.
 replace (4^Z.of_nat (S (ka+q))*(44370*1021^Z.of_nat (j-2)*v)) with
  (44370*1021^Z.of_nat (j-2)*(v*4^Z.of_nat (S (ka+q)))) by ring.
 rewrite <-V. ring.
Qed.
Lemma cancel15 h x y z : 15*(x-y)=z*mZ h -> y mod mZ h=x mod mZ h.
Proof.
 intro H. apply div_mod_eq;[apply mZ_pos| |apply Z.mod_mod;pose proof (mZ_pos h);lia].
 rewrite (Z.mod_eq x (mZ h) ltac:(pose proof (mZ_pos h);lia)).
 replace (y-(x-mZ h*(x/mZ h))) with (-(x-y)+(x/mZ h)*mZ h) by ring.
 apply Z.divide_add_r;[apply Z.divide_opp_r|apply Z.divide_factor_r].
 apply (Gauss _ 3);[|apply mZ_rp3]. apply (Gauss _ 5);[|apply mZ_rp5].
 exists z. lia.
Qed.
Theorem low_digits k i j d q p m :
  (2<=j)%nat -> (i=m+2*j)%nat -> (4<=m)%nat -> (k=d+2*m)%nat ->
  prefix_ok j d q p ->
  let h := (k+q)%nat in
  remT k i j mod mZ h = (AP (PK k)+1-Z.of_N (Tv (digit p m))) mod mZ h.
Proof.
  intros J I M D F h. assert (K : (3<=k)%nat) by lia.
  pose proof (proj1 F) as Q.
  assert (W : (2*S h<=P0K k)%nat)
    by (pose proof (pK_big k ltac:(lia)); unfold pK,h in *; lia).
  destruct (landing_digits k i j (S h) K W J ltac:(unfold expOK;lia)) as [z A].
  destruct (token_low k i j m q J I M ltac:(lia)) as [a T].
  destruct (word_value k j d q p m F ltac:(lia)) as [c C].
  fold h in T,C. rewrite (p4_eq (S h)) in A,T. fold (mZ h) in A,T.
  apply (cancel15 _ _ _ (z+c+a)). ring_simplify. lia.
Qed.
End lin3e493_match.

Module lin3e508_value.
Import lin3e9_unit lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e92_inv lin3e492_rem lin3e508_bound lin3e93_sweep lin3e508_size.
Local Open Scope Z_scope.
Lemma residue_floor y : residue15 y 2 (-32) ->
 Z.of_N y mod 4=0 /\ part y 1=0%N.
Proof.
 intros [z E]. change (p4 2) with 16 in E.
 split.
 - pose proof (Z.mod_pos_bound (Z.of_N y) 4 ltac:(lia)). rewrite Z.mod_eq in * by lia. lia.
 - apply N2Z.inj. unfold part. change (4^N.of_nat 1)%N with 4%N.
   rewrite N2Z.inj_mod,N2Z.inj_div. change (Z.of_N 4) with 4. change (Z.of_N 0) with 0.
   pose proof (Z.mod_pos_bound (Z.of_N y) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (Z.of_N y/4) 4 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia.
Qed.
Theorem residue_total k i j m y :
  (20<=k)%nat -> (2<=j)%nat -> (i=m+2*j)%nat -> (8<=m)%nat -> (2*m<=k)%nat ->
  Z.of_N y=AP (PK k)+1-remT k i j ->
  let x := factorY m j in
  residue15 y (2*m) (-32) /\
  residue15 y (k+(8*m+12)) (87*x-32+p4 k*(30*x+320)).
Proof.
  intros K J I M T Y x. set (w:=(k+(8*m+12))%nat).
  assert (W:(2*w<=P0K k)%nat)
    by (pose proof (pK_big k ltac:(lia)); unfold pK,w in *; lia).
  destruct (landing_digits k i j w ltac:(lia) W J ltac:(unfold expOK;lia)) as [b B].
  rewrite (splitY k i m j J I),<-Y in B. fold x in B.
  assert (R : residue15 y w (87*x-32+p4 k*(30*x+320))).
  { exists b. rewrite B. ring. }
  split; [|exact R].
  assert (U : residue15 y k (87*x-32))
    by (apply (shrink15 _ k w _ (30*x+320)); [unfold w;lia|exact R]).
  apply (shrink15 _ _ k _ (87*(1479*1021^Z.of_nat (j-2))*p4 5) T).
  replace (-32+p4 (2*m)*(87*(1479*1021^Z.of_nat (j-2))*p4 5)) with (87*x-32)
    by (unfold x,factorY;rewrite quad_plus;ring).
  exact U.
Qed.
End lin3e508_value.

Module lin3e509_amount.
Import lin3e9_inv lin3e35_kap lin3e508_bound lin3e92_wok lin3e93_sweep.
Local Open Scope Z_scope.
Lemma reduced_word y x h k :
 residue15 y k (-32) -> (3<=k<=S h)%nat ->
 Z.of_N y mod mZ h=Z.of_N x ->
 (x mod 64=32)%N.
Proof.
 intros H K R. destruct (keep15 y 3 k (-32) ltac:(lia) H) as [z E].
 change (p4 3) with 64 in E. apply N2Z.inj. rewrite N2Z.inj_mod,<-R.
 change (Z.of_N 64) with 64. change (Z.of_N 32) with 32.
 assert (L:(64|mZ h)) by (unfold mZ;change 64 with (4^3);apply pow_div92;lia).
 destruct L as [a A]. rewrite A,Z.mul_comm,(Z.rem_mul_r _ 64 a) by (pose proof (mZ_pos h);lia).
 rewrite (Z.mul_comm 64 (_ mod a)),Z.mod_add,Z.mod_mod by lia.
 pose proof (Z.mod_pos_bound (Z.of_N y) 64 ltac:(lia)). rewrite Z.mod_eq in * by lia. lia.
Qed.
End lin3e509_amount.
