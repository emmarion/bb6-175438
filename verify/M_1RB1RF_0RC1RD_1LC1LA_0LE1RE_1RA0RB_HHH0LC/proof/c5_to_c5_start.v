(* 9 former files, each a module of its old name. *)
From L3 Require lin3e53_q3d.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate e121_to_e202_path
 e12_to_e12_place e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e201_to_e203_parent e206_to_e618_low
 e209_to_zq_tail e210_to_e221_start e210_to_e690_price e214_to_h21_exact e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift
 e311_to_e525_entry e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra e361_to_h04_return e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin
 e39_to_w48_pow e488_to_e607_rise e494_to_h10_route e497_to_i26_chain e50_to_e87_run e53_to_e231_rear e56_to_e84_odd e74_to_e91_irr e74_to_e96_ind
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e329_single.
Import List lin3e91_irr lin3e53_q3d lin3e72_ind lin3e17_val.
Local Open Scope nat_scope.
Definition actualFb := Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924)).
Local Opaque lin3e91_irr.Fb1I.
End lin3e329_single.

Module lin3e202_blank.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition beyond := lin3e52_even.fzV lin3e53_e3.e3_P 0inf.
End lin3e202_blank.

Module lin3e212_five.
Import List lin3e36_res lin3e36_resK lin3e35_kap String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma fit8 : fitsK 5 5.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
End lin3e212_five.

Module lin3h04_relay.
Import lin3e17_law lin3e216_room lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e216_five lin3e218_return lin3e221_place lin3e92_inv
 lin3e219_cost lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma placed_gap n i m :
 let ka:=S (S n)+2 in
 (3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z -> (0<=remT ka i 2)%Z ->
 (2*p4 (lin3e218_return.depth n)<=Z.of_nat (gapAfter ka i 0 m))%Z.
Proof.
 intros ka M T. pose proof (kr_max ka ltac:(unfold ka;lia)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U.
 pose proof (compare_p4 (S (S (S (PK ka)))) (lin3e218_return.depth n)
   ltac:(unfold lin3e218_return.depth,lin3e216_five.height,sizeM,PEof,ka;lia)) as C.
 rewrite !fourS in C.
 pose proof (four_pos (PK ka)).
 unfold gapAfter,expense,fixedCost. change (2+0) with 2. lia.
Qed.
Local Opaque lin3e93_sweep.p4 PK.
End lin3h04_relay.

Module lin3h05_relay.
Import lin3e17_law lin3e79_room lin3e216_room lin3e213_contact lin3e38_lvk lin3e213_train lin3e218_space lin3e218_limit lin3e218_zero lin3m2_ahalf
 lin3e218_return lin3e225_path lin3e225_resume lin3e226_space lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma exit_funds2 n V h c b :
 (0<=V)%Z -> lin3e218_space.slack (exitSize n) h -> c<=4 ->
 Z.of_nat b=(Z.of_nat (residue0 (lin3e218_return.depth n) V h)-chargeChild (childP n) c)%Z ->
 (32*p4 (exitSize n)<=Z.of_nat b)%Z.
Proof.
 intros Vp S0' C E.
 destruct (exit_scale n) as (P & _ & J).
 pose proof (compare_p4 _ _ (proj1 J)) as F.
 pose proof (base_range (width0 (lin3e218_return.depth n))) as T.
 pose proof (proj1 (cOv_spec (width0 (lin3e218_return.depth n)))).
 pose proof (KdU_bnd (childP n) ltac:(lia)) as K.
 pose proof (lin3e17_law.LpN_Z (childP n)) as D0.
 unfold childP in D0. rewrite <-p4_eq,!fourS in D0.
 fold (childP n) in D0.
 pose proof (lin3e38_lvk.p4_lin (lin3e218_return.depth n) ltac:(unfold childP in P;lia)) as L.
 rewrite <-p4_eq in L.
 unfold lin3e218_space.slack in S0'. unfold residue0,free0,chargeChild,lin3e218_limit.credit in E.
 unfold width0 in *. lia.
Qed.
End lin3h05_relay.

Module lin3h07_width.
Import lin3e17_law lin3e79_room lin3e216_room lin3e213_contact lin3e38_lvk lin3e213_train lin3e218_space lin3e218_limit lin3e218_zero lin3m2_ahalf
 lin3e218_return lin3e225_path lin3e225_resume lin3e226_space lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma exit_funds3 n V h c b :
 (0<=V)%Z -> lin3e218_space.slack (exitSize n) h -> c<=4 ->
 Z.of_nat b=(Z.of_nat (residue0 (lin3e218_return.depth n) V h)-chargeChild (childP n) c)%Z ->
 (Z.of_nat h-224*p4 (exitSize n)<=Z.of_nat b)%Z.
Proof.
 intros Vp S0' C E.
 destruct (exit_scale n) as (P & _ & J).
 pose proof (compare_p4 _ _ (proj1 J)) as F.
 pose proof (base_range (width0 (lin3e218_return.depth n))) as T.
 pose proof (proj1 (cOv_spec (width0 (lin3e218_return.depth n)))).
 pose proof (KdU_bnd (childP n) ltac:(lia)) as K.
 pose proof (lin3e17_law.LpN_Z (childP n)) as D0.
 unfold childP in D0. rewrite <-p4_eq,!fourS in D0.
 fold (childP n) in D0.
 pose proof (lin3e38_lvk.p4_lin (lin3e218_return.depth n) ltac:(unfold childP in P;lia)) as L.
 rewrite <-p4_eq in L.
 unfold lin3e218_space.slack in S0'. unfold residue0,free0,chargeChild,lin3e218_limit.credit in E.
 unfold width0 in *. lia.
Qed.
End lin3h07_width.

Module lin3h21_width.
Import lin3r_rules lin3k_phi lin3e35_cst lin3e225_resume.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma charge_floor p c : 1<=p -> (-5*Z.of_nat p<=chargeChild p c)%Z.
Proof.
 intro Hp. unfold chargeChild.
 pose proof (lin3d18_frame.UO_nonneg p _ (2*Lp p-2) (or_intror eq_refl) ltac:(lia)) as U.
 fold (lin3d25_comp.Uout p) in U.
 rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen p Hp).
 pose proof (lin3e35_cst.kapG_le 1 p) as Kp. lia.
Qed.
End lin3h21_width.

Module lin3i26_open.
Import lin3e38_lvl lin3e39_inst lin3e92_crossz lin3e38_sz lin3e224_cross lin3e38_fin lin3e225_packet lin3e354_return lin3r_rules lin3t_round lin3k_phi
 lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e17_val lin3e17_law lin3d0_closure lin3e216_room lin3e226_descent lin3e213_contact lin3e38_lvk
 lin3e213_train lin3e36_res lin3e209_supply lin3e203_ret lin3e36_resK lin3e213_pair lin3e83_law lin3e203_parent lin3e201_apply lin3e216_five lin3e218_space
 lin3e218_zero lin3e218_return lin3e360_limit lin3e361_train lin3e480_early lin3e360_pair lin3e360_gap lin3e365_bound lin3e137_cnt lin3e221_loop lin3e92_inv
 lin3h04_relay lin3e224_merge lin3e225_path lin3e225_born lin3e225_resume lin3e226_space lin3e20_zone lin3h05_relay lin3e354_exit lin3e35_kap lin3e9_inv
 lin3e532_budget lin3e93_sweep lin3h07_width lin3h21_exact lin3h21_width lin3h04_contact lin3h03_start lin3h03_near lin3e483_back lin3e484_both
 lin3e483_uniform lin3e354_birth lin3e499_contact lin3e498_band lin3e494_front lin3e494_place lin3e231_size lin3e225_short lin3e225_contact lin3e360_open
 lin3e493_land lin3e223_return lin3e223_cycle lin3e224_class lin3e221_place lin3e223_place lin3i26_chain lin3e226_exit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma incoming_limit_band ka d y :
 (3<=ka)%nat -> highBand ka d -> (Z.of_nat y<=120*p4 (qHigh ka))%Z ->
 (Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka))%Z.
Proof.
 intros K (_ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (lvg2_K ka K) as H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 pose proof (compare_p4 (upperP ka) (qHigh ka) ltac:(unfold qHigh;lia)) as Q. rewrite !p4_eq in Q.
 unfold upperMass. cbv zeta. rewrite (KR_R _ R). rewrite p4_eq in Y |- *.
 lia.
Qed.
Lemma stop_limit_band n d y A t c :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 highBand ka d -> (Z.of_nat y<=120*p4 (lin3e218_return.depth n))%Z ->
 collisionData q (upperDebt ka d y) (upperMass ka d y) p A t c ->
 (Z.of_nat (3+t)<=256*p4 q+3)%Z.
Proof.
 intros ka q p H Y C.
 pose proof (counter_stop _ _ _ _ _ _ _ C) as T.
 pose proof (exit_scale n) as (_ & E & _). fold ka q p in E.
 pose proof (compare_p4 (lin3e218_return.depth n) q ltac:(unfold p,childP in E;lia)).
 pose proof (incoming_limit_band ka d y ltac:(unfold ka,level;lia) H ltac:(fold q;lia)) as Z0.
 fold q in Z0. lia.
Qed.
Theorem high_width_band n d y rho m l Xs X g r :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in let L:=highLeft l Xs X in
 highBand ka d -> highPaid ka d rho m ->
 (p4 (lin3e218_return.depth n)<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 (lin3e218_return.depth n))%Z ->
 (196*p4 (lin3e218_return.depth n)<=Z.of_nat g)%Z ->
 ready q D B /\ (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 exists A t c W h,
 collisionData q D B p A t c /\ length W=S q /\
 (Ew W=4*value q D+4)%Z /\ Z.of_nat h=(Z.of_nat g-chargeChild p c)%Z /\
 3+t+rl (enc (2::dg W))=B+6 /\
 highState ka l Xs X y (obstruction p g r) rho m -[tm]->+ childAt p A t (g-c) L r /\
 childAt p A t (g-c) L r -[tm]->+ highReturn p L (3+t) W h r.
Proof.
 intros ka q p D B L U O (Y & T) G.
 pose proof (gap_for_stop n y Y) as A0. fold ka q in A0.
 destruct (contact_band ka (lin3e218_return.depth n) d y rho m l Xs X (obstruction p g r)
   ltac:(unfold ka,level;lia) (far_scales n) U O ltac:(lia) T) as (R & E & _).
 split;[exact E|]. split;[exact R|]. fold ka q D in R.
 assert (Q:5<=q) by (unfold q,qHigh,upperP,Pnx;lia).
 assert (P:2<=p) by (unfold p,childP,lin3e218_return.depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ Q) as Z0. rewrite <-p4_eq in Z0.
 pose proof (base_range q) as Z1.
 assert (V:(12*Z.of_nat q<=value q D)%Z) by (unfold value;clear - R Z0 Z1;lia).
 destruct (high_values ka d y rho m O ltac:(lia)) as (J & K & M).
 destruct (birth_free q D B p rho (N.to_nat m) (y-4)
    ltac:(lia) ltac:(lia) ltac:(lia) V J K M) as (A & t & c & C & Path).
 destruct (funded n g G) as (G0 & F).
 destruct (returned_width q D B p A t c g P ltac:(lia) C F) as (W & h & W0 & W1 & W2 & Width & Ret).
 exists A,t,c,W,h.
 exact (conj C (conj W0 (conj W1 (conj W2 (conj Width (conj (Path L g r G0) (Ret L r))))))).
Qed.
(* At the second pair, index 7 may precede the origin or already be
   aligned. Both transitions leave exactly the same contact token. *)
Import lin3e360_next lin3e360_drop lin3e361_credit lin3e361_merge lin3e196_born.
Lemma line_pair ka j s :
 8<=ka -> 6<=i0K ka -> birth_cost (P0K ka) j -> j<=4 ->
 Z.of_nat s=sentE ka 5 j ->
 exists e t, N.of_nat t=Z.to_N (lin3e484_both.amount ka 7) /\ short_space (PK ka) e /\
 forall l b r, lin3e205_turn.input ka 7 s l (lin3e197_span.behind (baseE ka) b r) -[tm]->+
 near (PK ka) e (lin3r_round.ls l [2;t]) b r.
Proof.
 intros K8 J Bj Cj S1. assert (H:3<=ka) by lia.
 pose proof (sent_big ka 5 j H ltac:(lia) Bj) as L. rewrite <-S1 in L.
 pose proof (PZ ka H) as Pg.
 destruct (le_dec 8 (i0K ka)) as [J8|J8].
 - destruct (retreat ka 5 j s H ltac:(lia) Bj S1 L)
     as (j2 & e & t & Bj2 & Cj2 & _ & Et & _ & Se & Path).
   exists e,t. split;[|exact (conj Se Path)].
   pose proof (lZ ka H) as Lg.
   rewrite (proj1 (pre_amount ka 7 H ltac:(lia))).
   rewrite (birth_round (P0K ka) _ ltac:(clear - Lg Pg ka;lia) Bj2) in Et.
   change (Z.of_nat t=early_amount ka 7) in Et. rewrite <-Et. lia.
 - set (a:=7-i0K ka).
   assert (I:i0K ka+a=7) by (unfold a;lia).
   assert (N:a+4<=9) by lia.
   destruct (fits_open ka ltac:(lia)) as (_ & F).
   destruct (next_base ka 9 a s H F ltac:(lia) L) as ((U1 & _) & Next).
   rewrite S1 in U1. rewrite I in Next.
   destruct (one_paid ka 9 5 a j s H ltac:(lia) (eq_sym I) F ltac:(lia) Bj Cj S1 U1)
     as (e & G & (Lo1 & _) & _ & Fresh).
   exists e,(Z.to_nat (tok1 ka (i0K ka+a))). split.
   { rewrite <-I,(aligned_amount ka a 9 H F ltac:(lia)). lia. }
   split.
   { pose proof (four_pos (P0K ka)).
     split;[unfold PK;lia|]. split;[lia|]. rewrite G. exact (credit_bound ka 9 5 _ _ H ltac:(lia) Bj F N). }
   intros l b r. eapply progress_evstep_trans;[exact (Next l _)|].
   replace (baseE ka) with (S (PK ka)) by (unfold baseE,PK;lia). exact (Fresh l _).
Qed.
(* All three ways of reaching the first complete return give this same budget. *)
Definition prepared n Fb g r src :=
 let ka:=level n in let z:=lin3e218_return.depth n in
 exists (V:Z) (m Hh:nat),
 (0<=V)%Z /\ (Z.of_nat m<=110*p4 z)%Z /\ (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z /\
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g -> lin3e218_space.slack z2 Hh) /\
 (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z /\ (3*p4 z<=Z.of_nat m)%Z /\
 src -[tm]->+ lin3e494_place.returned ka 7 0 (from_index (S n) Fb 9) m (frozen0 z (residue0 z V Hh) r).
Theorem prepare_above n Fb g r src :
 let ka:=S (S n)+2 in
 8<=ka -> lin3e218_space.ample (lin3e218_return.depth n) g ->
 irr_started n Fb g r src -> prepared n Fb g r src.
Proof.
 intros ka K8 Room (x & y & V & u & c & v & Yb & X & W & U & Bc & C4 & (Lo & Hi) & Run).
 fold ka in Yb,X,U,Bc,Lo,Hi,Run.
 assert (H:3<=ka) by (unfold ka;lia). assert (J:6<=i0K ka).
 { unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)). pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
 set (p:=P0K ka) in *.
 assert (Fund:(64*p4 (baseE ka)<=Z.of_nat v)%Z).
 { pose proof (compare_p4 (S (S (S (baseE ka)))) (S (tsize p))
     ltac:(unfold baseE,tsize,p;lia)) as T.
   rewrite !fourS in T. rewrite fourS in Lo. lia. }
 destruct (early_descent ka 5 v H ltac:(lia) Fund)
   as (j & s & b & Bj & Cj & (S1 & S1b) & (Eb & Lb) & T).
 pose proof (left_ceiling ka 5 j v H ltac:(lia) Cj) as Ceil.
 assert (Bb:(Z.of_nat b<=3*p4 (S (tsize p)))%Z) by (fold ka p;lia).
 destruct (line_pair ka j s K8 J Bj Cj S1) as (e & t & I7 & Se & Path).
 destruct (irr_rear3 n g x y V u c r ltac:(fold ka;(clear - J ka;lia)) Yb X W U C4 Room)
   as (Y & Hh & (Y0 & Y1) & Sl & Sl2 & Rear & Hg).
 fold ka in Y0,Y1.
 set (X0:=N.of_nat t).
 set (l:=from_index (S n) Fb 9).
 destruct (contact_out n e b Y Hh g l X0 r Se (conj Lb Bb) (conj Y0 Y1) Sl Hg) as ((V0 & V1 & V2 & V3) & M & Cont).
 fold ka in Cont. exists (contactV n e b Y),(count0 (lin3e218_return.depth n) (contactV n e b Y) (contactB n e b Y)),Hh.
 split;[exact V0|]. split;[exact V1|]. split;[exact V2|]. split;[exact Sl2|]. split;[exact V3|]. split;[exact M|].
 unfold X0 in Cont. rewrite I7 in Cont at 2.
 eapply progress_trans;[exact Run|].
 rewrite take_pair by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));(clear - H0; lia)).
 eapply progress_trans;[exact (T _ _)|].
 rewrite seven_pair.
 eapply progress_trans;[exact (Path l b _)|].
 rewrite Rear.
 unfold btoks in Cont. cbn [flat_map app] in Cont. rewrite Nat2N.id in Cont. exact Cont.
Qed.
Lemma small_rem_exp ka i :
 (3<=ka)%nat -> lin3e92_inv.expOK i 2 -> (capK ka<=tokJ ka i 2)%Z ->
 (remT ka i 2<=8*p4 (PK ka))%Z.
Proof.
 intros K V C. destruct (remT_range ka K i 2 ltac:(lia) V C) as (_ & L & _).
 pose proof (lin3e38_sz.regP ka K) as R. rewrite (lin3e38_sz.AP_R _ R) in L.
 pose proof (lin3e38_sz.L_A _ R). rewrite p4_eq. lia.
Qed.
Lemma placed_cap_exp n m :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 (Z.of_nat m<=110*p4 z)%Z -> (remT ka 9 2<=8*p4 (PK ka))%Z ->
 (Z.of_nat (gapAfter ka 9 0 m)<=120*p4 z)%Z.
Proof.
 intros ka z M R. assert (K:3<=ka) by (unfold ka;lia).
 pose proof (compare_p4 (S (S (S (PK ka)))) z
   ltac:(unfold z,lin3e218_return.depth,lin3e216_five.height,sizeM,PEof,ka;lia)) as Cp.
 rewrite !fourS in Cp.
 pose proof (four_pos (PK ka)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U. rewrite <-p4_eq,fourS in U.
 pose proof (PZ ka K) as Pz. pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;lia)) as Lin. rewrite <-p4_eq in Lin.
 pose proof (KR_K ka K) as Kr.
 unfold gapAfter,expense,fixedCost. change (2+0) with 2. lia.
Qed.
Lemma peel_open n Fb :
 from_index (S n) Fb 9 = lin3e486_front.two_in (level n) 7 (relayStack (level n) 9 (from_index (S n) Fb 25)).
Proof.
 unfold from_index.
 replace (cntA (S n) false-9) with (16+(cntA (S n) false-25))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
(* From the state after the first contact with the rear to date 0, for any contact: V, m, Hh are its value, count and gap. *)
Theorem open_to_exit n Fb g r src :
 let ka:=S (S n)+2 in
 5<=ka -> lin3e218_space.ample (exitSize n) g -> prepared n Fb g r src ->
 exists y b u v,
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z /\ (16*p4 (exitSize n)<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\
 (forall res, exitSize n<=res -> lin3e218_space.ample res g -> lin3e532_budget.creditAt res (exitSize n) b) /\
 lin3e224_rear.carryData ka 17 2 u v /\
 src -[tm]->+ stackExit n (lin3e225_contact.highLeft (from_index (S n) Fb 25) (stripe ka 23 4) (bigToken u v)) y b r.
Proof.
 intros ka K8 Big (V & m & Hh & Vp & Mup & Res & Sl2 & Up & M & Run).
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (lin3e226_space.exit_scale n) as (_ & _ & Es).
 set (z:=lin3e218_return.depth n) in *.
 set (G:=residue0 z V Hh) in *.
 set (R:=frozen0 z G r) in *.
 destruct (early_data ka 9 2 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & [A0 _] & Cap9 & _).
 assert (Rm:(0<=remT ka 9 2)%Z) by lia.
 pose proof (lin3h04_relay.placed_gap n 9 m M Rm) as Wb. fold ka z in Wb.
 pose proof (placed_cap_exp n m Mup
   (small_rem_exp ka 9 K ltac:(unfold lin3e92_inv.expOK;lia) Cap9)) as Wcap. fold ka z in Wcap.
 set (l:=from_index (S n) Fb 25).
 destruct (lin3e494_place.early_placement ka 7 0 m (relayStack ka 9 l) R
   ltac:(lia) ltac:(lia) ltac:(lia) (train_funds n m M)) as (_ & _ & Place).
 destruct (open_chain ka 1 (gapAfter ka 9 0 m) l R z ltac:(lia) K8 (deep_upper n) (conj Wb Wcap))
   as (s & x & u & v & rho & aa & _ & C2 & (Ylo & Yup) & Bd & Z0 & Chain).
 cbv zeta in C2,Ylo,Yup,Bd,Z0,Chain.
 set (y:=upperRemainder ka s (cycleRear ka 9 0 (gapAfter ka 9 0 m))) in *.
 set (dd:=balanced ka (remT ka 9 2)) in *.
 destruct (high_width_band n dd y rho aa l (stripe ka 23 4) (bigToken u v) G r Bd Z0 (conj Ylo Yup) Res)
   as (Rdy & Dd & A1 & t & cost & Wd & h & J & Len & Vv & Gh & Width & Run4 & Ret).
 assert (C4:cost<=4) by (destruct J as (? & ? & ? & ? & _ & _ & C4 & _);exact C4).
 pose proof (exit_funds2 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;lia) Big) C4 Gh) as Funds.
 pose proof (stop_limit_band n _ _ _ _ _ Bd Yup J) as Z9.
 destruct (exit_width n _ Wd h Dd Len Vv ltac:(clear - Funds;lia)
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
   as (y2 & b2 & End & Token & Price & Bound & _).
 match type of Price with (_=_-?cc)%Z => assert (Cost:(cc<=16*p4 (exitSize n))%Z) end.
 { pose proof (four_pos (exitSize n)) as P4.
   destruct (exit_width n _ Wd (Z.to_nat (32*p4 (exitSize n))) Dd Len Vv ltac:((clear - P4; lia))
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
    as (y3 & b3 & _ & _ & Pr3 & Bd3 & _). (clear - Bd3 P4 Pr3 dd y; lia). }
 pose proof (exit_funds3 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;(clear - Es; lia)) Big) C4 Gh) as Funds3.
 exists y2,b2,u,v. split;[exact Token|]. split;[exact Bound|]. split.
 { pose proof (lin3e226_descent.train_floor _ _ _ (parent_range n _ Dd)) as Tf.
   pose proof (charge_floor (childP n) cost ltac:(destruct (lin3e226_space.exit_scale n) as (P1' & _);unfold childP in *;(clear - P1'; lia))) as Cf.
   pose proof (four_pos (S (exitSize n))) as P4.
   unfold lin3e226_descent.exitCost in Price. fold G in Up. clear - Tf Cf P4 Price Gh Up. lia. }
 split.
 { intros res Le0 Am.
   pose proof (Sl2 res ltac:(unfold z,lin3e218_return.depth in Es;(clear - Es Le0; lia)) Am) as Sl3.
   pose proof (compare_p4 _ _ Le0) as Cp. pose proof (four_pos (exitSize n)) as P4.
   assert (Pw:(0<=lin3e203_ret.power (exitSize n))%Z) by (unfold lin3e203_ret.power;apply Z.pow_nonneg;(clear; lia)).
   unfold lin3e532_budget.creditAt,lin3e218_space.slack in *. clear - Sl3 Cp P4 Pw Funds3 Cost Price. lia. }
 split;[exact C2|].
 eapply progress_trans;[exact Run|]. rewrite peel_open. change (level n) with ka.
 eapply progress_trans;[exact Place|]. eapply progress_trans;[exact Chain|].
 eapply progress_trans;[exact Run4|]. eapply progress_trans;[exact Ret|exact End].
Qed.
End lin3i26_open.

Module lin3c5_start.
(* At level 5 the initial pair is incomplete. Its return has the usual budget. *)
Import List lin3e38_sz lin3e35_kap lin3e38_l1c lin3e218_pair lin3r_rules lin3e368_origin lin3e115_entry lin3e212_five lin3e212_short lin3e218_return
 lin3e221_place lin3e36_res lin3e203_parent lin3e203_ret lin3e210_pair lin3e210_six lin3e213_pair lin3e218_space lin3e201_apply lin3e221_loop lin3e221_partial
 lin3e221_start.
Local Open Scope nat_scope.
Notation Fb5 := lin3e329_single.actualFb.
Lemma count_even m : Nat.even m=true -> lin3e137_cnt.cntA m false-9=lin3e137_cnt.cntA m true-2*4.
Proof. intro E. unfold lin3e137_cnt.cntA. rewrite E. lia. Qed.
Local Opaque lin3e137_cnt.cntA.
Lemma first_pair L : left6 L=two_more 5 1 (restAt 5 true count5 4 L).
Proof.
 transitivity (restAt 5 true count5 3 L);[unfold left6,restAt,count5;reflexivity|].
 exact (split_at 5 true count5 3 L ltac:(change (6<=7);lia) (Nat.le_trans 8 16 _ ltac:(lia) enough_pairs)).
Qed.
Lemma first_state Fb m r : walking 5 3 0 (Returned m) (restAt 5 true count5 4 (lin3e96_ind.Lres 2 Fb)) r=
 lin3e494_place.returned 5 7 0 (lin3e360_open.from_index 2 Fb 9) m r.
Proof.
 unfold lin3e494_place.returned. rewrite (lin3e502_tower.stripe_blocks 5 7 0 5 ltac:(lia) ltac:(change (4<=7);lia) fit8 ltac:(change (5<=5);lia)).
 unfold walking,restAt,lin3e360_open.from_index,count5. change (i4K 5 3) with 7.
 rewrite (count_even 2 eq_refl).
 reflexivity.
Qed.
Local Opaque lin3e96_ind.Lres lin3e329_single.actualFb count5 lin3e218_return.depth sizeV.
Theorem prepare5 Fb rear r src :
 ample (depth 1) rear -> lin3h03_start.irr_started 1 Fb rear r src ->
 lin3i26_open.prepared 1 Fb rear r src.
Proof.
 intros Room (x & y & V & u & c & v & Y & X & W & U & _ & C & B & R).
 destruct (lin3h21_exact.irr_rear3 1 rear x y V u c r (le_n _) Y X W U C Room) as (g & h & G & H & Sl & Eq & Hg).
 assert (F:ready_pair 1 5 1 v g h) by exact (conj fit8 (conj (le_n 5) (conj lin3e211_gate.gate5 (conj B (conj G H))))).
 destruct (next_pair 5 3 1 v ltac:(clear;lia) enough5 ltac:(clear;lia) (proj1 B)) as [_ A].
 assert (Er:lin3h03_start.irrBack 1 rear x y V u c r=end_train (countT 5) g (lin3c3_marker.mk6 *> end_train (sizeV (t0 1)) h r)).
 { exact (f_equal (Nat.iter 6 (@Streams.tl Sym)) Eq). }
 destruct (normalize_six 1 5 1 v g h r (left6 (lin3e96_ind.Lres 2 Fb)) F) as (d1 & P & S1).
 rewrite first_pair in S1.
 destruct (partial_merge 1 5 1 v (restAt 5 true count5 4 (lin3e96_ind.Lres 2 Fb)) g h r d1 F S1) as ((Opos & Sp & rho & k & Short) & M3 & Res & d2 & P2 & (_ & _ & E2)).
 pose proof (lin3e225_gap.early_limit 1 5 1 v g h rho k F Short Opos) as M1.
 exists (outputV 1 1 v g),(returnCount 1 1 v g),h.
 split;[exact Opos|]. split;[exact M1|]. split;[exact Res|]. split;[exact Sl|].
 split;[exact (Z.le_trans _ _ _ Sp (proj1 (Nat2Z.inj_le _ _) Hg))|]. split;[exact M3|].
 eapply progress_trans;[|exact (eq_ind _ (fun c0 => d1 -[tm]->+ c0) P2 _ (eq_trans E2 (first_state Fb _ _)))]. eapply progress_trans;[|exact P].
   eapply progress_trans;[exact R|]. rewrite <-(lin3h03_start.irr_residual 2 Fb),six_input. change (level 1) with 5. rewrite <-Er. exact (A (left6 (lin3e96_ind.Lres 2 Fb)) _).
Qed.
End lin3c5_start.
