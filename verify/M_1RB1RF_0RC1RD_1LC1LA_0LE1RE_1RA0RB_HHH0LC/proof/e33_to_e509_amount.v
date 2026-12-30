(* 9 former files, each a module of its old name. *)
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

Module lin3e492_rem.
(* Either orientation of the low window follows from the same price. *)
Import lin3e9_unit lin3e35_kap lin3e35_hcr lin3e35_cst lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e482_price.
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
    by (apply lin3e35_wok.pow_divide; unfold PK; lia).
  destruct B as [b B]. rewrite <- (p4_eq w) in B.
  pose proof (pow4_L (PK k)) as A. rewrite B in A.
  rewrite AP_K by exact K. exists (30*b-q). ring_simplify. lia.
Qed.
(* The token is 11 modulo 12 and the register width is a multiple
   of four, fixing the last digit independently of the window. *)
Lemma rem_four ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 remT ka i j mod 4=1.
Proof.
 intros K J E. pose proof (tok_div3 ka K i j J E) as T. rewrite KR_K in T by exact K.
 pose proof (lin3e105_model.tokJ_m12 ka i j J ltac:(unfold expOK in E;lia)).
 pose proof (lin3e35_wok.P_four ka K). lia.
Qed.
End lin3e492_rem.

Module lin3e703_bound.
Import lin3e35_kap lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e33_l2 lin3e26_step lin3e35_hcr lin3e222_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Import lin3e32_scal lin3e37_winc lin3e36_res lin3e492_rem lin3e93_sweep lin3e493_match lin3e9_inv.
(* Count from the first paid pair, at (i+2,j+1). This includes the
   opening, whose preceding pair has no level-two price. *)
Lemma cycle_identity ka i j w : (3<=ka)%nat ->
 let r:=remT ka (i+2) (S j) in let s:=remT ka (i+4) (S j) in
 let t:=remT ka (i+6) (S (S j)) in
 childTest ka (i+6) (S (S j)) w+Z.of_nat w =
 cycleGap ka i j + (128*m4K ka*(t-r)+32*m4K ka-15*Z.of_nat (PK ka)-r-26-4*s).
Proof.
 intros K r s t. pose proof (Br_K ka K).
 unfold childTest,cycleGap. fold r s t. ring_simplify. lia.
Qed.
(* The two paid remainders are eight bits apart. Their weighted
   sum contributes the common coefficient 1+4*256. *)
Lemma cycle_digits ka i j g w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat -> (1<=j)%nat -> expOK (i+2) (S j) ->
 Z.of_nat g=cycleGap ka i j ->
 exists z,15*childTest ka (i+6) (S (S j)) g=1600*p4 ka+275+1025*Yq ka (i+2) (S j)+p4 w*z.
Proof.
 intros K W J E G.
 destruct (rem_digits ka (i+2) (S j) w K W ltac:(lia) E) as [a A].
 destruct (rem_digits ka (i+4) (S j) w K W ltac:(lia) ltac:(unfold expOK in *;lia)) as [b B].
 replace (i+4)%nat with (i+2+2)%nat in B by lia.
 rewrite (lin3e105_model.Yq_shift ka (i+2)%nat (S j) E) in B.
 replace (i+2+2)%nat with (i+4)%nat in B by lia.
 assert (P:3*Z.of_nat (PK ka)=46*p4 ka-16).
 { pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)). unfold PK. rewrite p4_eq. lia. }
 destruct (lin3e35_wok.pow_divide 4 (Z.of_nat w) (Z.of_nat (PK ka)) ltac:(unfold PK;lia)) as [h H].
 pose proof (cycle_identity ka i j g K) as T. cbv zeta in T. rewrite G,H,<-p4_eq in T.
 exists (15*(128*h*(remT ka (i+6) (S (S j))-remT ka (i+2) (S j))+32*h)-a-4*b).
 ring_simplify. ring_simplify in T. lia.
Qed.
(* The same bound applies at every crossing ratio. *)
Lemma test_limits ka i j w a b :
 (3<=ka)%nat -> (1<=j)%nat -> expOK (i+2) (S j) ->
 0<remT ka (i+2) (S j) -> Z.of_nat w=cycleGap ka i j ->
 0<a -> a*(D0K ka+4*remT ka (i+6) (S (S j)))<=b*m4K ka ->
 let y:=childTest ka (i+6) (S (S j)) w in
 100*m4K ka<=y /\ 8*a*y<b*4^Z.of_nat (2*S (PK ka)+2).
Proof.
 intros K J E R W A H y.
 pose proof (remT_f ka K (i+2) (S j) ltac:(lia) E) as F.
 replace (i+2+2)%nat with (i+4)%nat in F by lia.
 pose proof (remT_re ka K (i+4) (S j) ltac:(lia) ltac:(unfold expOK in *;lia)) as G.
 replace (i+4+2)%nat with (i+6)%nat in G by lia. rewrite reOf_val in G.
 pose proof (cycle_identity ka i j w K) as M. cbv zeta in M. fold y in M.
 pose proof (a_ge ka K). pose proof (hcr0_K ka K).
 set (r:=remT ka (i+2) (S j)) in *. set (s:=remT ka (i+4) (S j)) in *.
 set (t:=remT ka (i+6) (S (S j))) in *. set (x:=m4K ka) in *.
 assert (Lo:x+r+4*s<=x*(t-r)).
 { pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) (ltac:(lia):1+r+4*s<=t-r)).
   nia. }
 split;[lia|].
 assert (U:8*y<256*x*(D0K ka+4*t)) by nia.
 replace (4^Z.of_nat (2*S (PK ka)+2)) with (256*(x*x)).
 - apply (Z.mul_lt_mono_pos_l a _ _ A) in U.
   pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) H). lia.
 - replace (Z.of_nat (2*S (PK ka)+2)) with (4+(Z.of_nat (PK ka)+Z.of_nat (PK ka))) by lia.
   rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
Theorem test_core ka i j w a b :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 0<a -> a*(D0K ka+4*remT ka (i+6) (S (S j)))<=b*m4K ka ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in
 0<=y /\ 8*a*y<b*4^Z.of_nat (2*S (PK ka)+2) /\
 lin3e28_cert.winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N y mod 4^N.of_nat (S (ka+4)))=true.
Proof.
 intros K J V C A B W y. assert (E:expOK i j) by (unfold expOK,valOKh in *;lia).
 assert (R:0<remT ka (i+2) (S j)).
 { rewrite <-(remT_re ka K i j J E),reOf_val.
   destruct (remT_range ka K i j J E C) as (U & _). unfold lin3e9_unit.RloN in U.
   pose proof (hcr0_K ka K). lia. }
 destruct (test_limits ka i j w a b K ltac:(lia) ltac:(unfold expOK in *;lia) R W A B) as (L & T).
 fold y in L,T. assert (Y:0<=y) by (pose proof (a_ge ka K);lia).
 split;[exact Y|]. split;[exact T|].
 (* At a full window the price term is a multiple of the modulus. *)
 destruct (cycle_digits ka i j w (S (ka+4)) K ltac:(pose proof (P_ka ka K);unfold PK in *;lia)
   ltac:(lia) ltac:(unfold expOK in *;lia) W) as (z & Z).
 destruct (Z.divide_trans _ _ _ (mj_mZ ka K)
   (Yq_div ka (i+2) (S j) ltac:(unfold valOKh in *;lia))) as (p & Q).
 fold y in Z. rewrite !p4_eq,Q in Z.
 pose proof (Yc_Z ka K) as M. pose proof (Yc_range ka K) as G.
 rewrite (to_N_mod _ (ka+4) Y).
 rewrite (cancel15 (ka+4) (YcK ka) y (-(1025*p+z))).
 - rewrite Z.mod_small by exact G. exact (winC_K ka K).
 - unfold mZ. ring_simplify in Z. ring_simplify. lia.
Qed.
Theorem extended_test ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 D0K ka + 4*remT ka (i+6) (S (S j))<=20*m4K ka ->
 Z.of_nat w=cycleGap ka i j ->
 childOK ka (i+6) (S (S j)) w.
Proof.
 intros K J V C H W.
 destruct (test_core ka i j w 1 20 K J V C ltac:(lia) ltac:(lia) W) as (N & B & Win).
 split;[exact N|]. split;[lia|exact Win].
Qed.
End lin3e703_bound.

Module lin3e480_prices.
Import Individual62 String lin3e36_res lin3e137_cnt lin3e83_law lin3e115_entry lin3e134_tok lin3e134_pat lin3e94_reg lin3e92_inv lin3e92_crossz.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma bandR_Y ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
  (bandR ka i j=true <-> 160*Yq ka i j<2^pK ka).
Proof.
  intros K J E. unfold bandR. rewrite Z.leb_le, <-(band_Y ka K i j J E).
  pose proof (Price.budget ka i j K J E) as T. unfold lin3e701_range.deficit in T.
  pose proof (Price.width ka). lia.
Qed.

(* The same exponent margin pays for both crossing and merging. *)
Lemma price_bound ka i j :
 (3<=ka)%nat -> (2<=j)%nat -> 0<=expZ i j ->
 4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15<=pK ka ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J E I.
 assert (T:2*Z.of_nat ka+25+10*Z.of_nat (j-2)<=xiZ ka i j) by (unfold xiZ;lia).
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
 apply (proj2 (band_small ka K i j E)) in A.
 split.
 - apply (proj2 (cross_Y ka K i j J E)). pose proof (Yq_pos ka K i j J E). lia.
 - apply (proj2 (bandR_Y ka i j K J E)). exact A.
Qed.
Lemma linear_price ka i j :
 (4<=ka)%nat -> (2<=j)%nat -> (i<=12*ka)%nat -> 0<=expZ i j ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I E. apply price_bound; [lia|exact J|exact E|].
 pose proof (pK_big ka ltac:(lia)). unfold expZ in E. lia.
Qed.
End lin3e480_prices.

Module lin3e492_band.
Import lin3e35_hcr lin3e92_inv lin3e115_entry lin3e222_guard lin3e37_lean lin3e480_prices lin3e26_step lin3e94_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Import lin3e703_bound lin3e35_kap.
Lemma narrow_test ka i j w :
 (4<=ka)%nat -> (1<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in
 100*m4K ka<=y /\ 8*y<4^Z.of_nat (2*S (PK ka)+2).
Proof.
 intros K J E I W. assert (H:(3<=ka)%nat) by lia.
 assert (D:expOK (i+2) (S j)) by (unfold expOK in *;lia).
 pose proof (proj1 (linear_price ka (i+2) (S j) K ltac:(lia) ltac:(lia) D)) as C.
 destruct (remT_range ka H (i+2) (S j) ltac:(lia) D C) as (U & _). unfold lin3e9_unit.RloN in U.
 pose proof (proj2 (linear_price ka (i+6) (S (S j)) K ltac:(lia) I
   ltac:(unfold lin3e134_tok.expZ;unfold expOK in D;lia))) as B.
 unfold bandR in B. apply Z.leb_le in B.
 destruct (test_limits ka i j w 1 1 H J D ltac:(lia) W ltac:(lia) ltac:(lia)) as (L & T). lia.
Qed.
Lemma cycle_bounds ka i j w :
 (4<=ka)%nat -> (2<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in 0<=y /\ 2*y<=m5K ka.
Proof.
 intros K J E I W. destruct (narrow_test ka i j w K ltac:(lia) E I W) as (L & T).
 pose proof (a_ge ka ltac:(lia)). lia.
Qed.
End lin3e492_band.

Module lin3e508_value.
Import lin3e9_unit lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e92_inv lin3e492_rem lin3e508_bound lin3e93_sweep lin3e508_size.
Local Open Scope Z_scope.
Theorem residue_total k i j m y :
  (2<=j)%nat -> (i=m+2*j)%nat -> (2<=m)%nat -> (2*m<=k)%nat ->
  Z.of_N y=AP (PK k)+1-remT k i j ->
  let x := factorY m j in
  residue15 y (2*m+3) (-32) /\
  residue15 y (k+(12*m+14)) (87*x-32+p4 k*(30*x+320)).
Proof.
  intros J I M T Y x. set (w:=(k+(12*m+14))%nat).
  assert (W:(2*w<=P0K k)%nat)
    by (pose proof (pK_big k ltac:(lia)); unfold pK,w in *; lia).
  destruct (landing_digits k i j w ltac:(lia) W J ltac:(unfold expOK;lia)) as [b B].
  rewrite (splitY k i m j J I),<-Y in B. fold x in B.
  assert (R : residue15 y w (87*x-32+p4 k*(30*x+320))).
  { exists b. rewrite B. ring. }
  split; [|exact R].
  (* The high coefficient 320 is a multiple of 4³. Three more
     digits beyond 2m suffice even for the two opening contacts. *)
  set (f:=1479*1021^Z.of_nat (j-2)*p4 2).
  assert (F:x=p4 (2*m+3)*f).
  { unfold x,f,factorY. replace (2*m+5)%nat with (2*m+3+2)%nat by lia. rewrite quad_plus. ring. }
  apply (shrink15 y (2*m+3) w (-32) ((87+30*p4 k)*f+5*p4 (k-2*m)) ltac:(unfold w;lia)).
  replace (-32+p4 (2*m+3)*((87+30*p4 k)*f+5*p4 (k-2*m))) with (87*x-32+p4 k*(30*x+320)).
  - exact R.
  - rewrite F,(p4_split _ _ T),!(quad_plus (2*m) 3). change (p4 3) with 64. ring.
Qed.
End lin3e508_value.
