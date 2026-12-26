From BusyCoq Require TM.
From L3 Require lin3e224_margin.
From L3 Require Import lin3e38_lvl lin3e39_inst lin3e39_sz.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e92_crossz lin3e221_next lin3e38_sz lin3e224_cross lin3e38_fin lin3e225_packet lin3e354_return.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3e96_ind lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e17_law lin3e190_merge lin3d0_closure lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e202_path lin3e216_room lin3e226_descent lin3e361_end lin3e213_contact lin3e38_lvk lin3e213_train lin3e36_res lin3e209_supply lin3e203_ret lin3e36_resK lin3e213_pair lin3e115_entry lin3e83_law lin3e203_parent lin3e201_apply lin3e201_law lin3e216_five lin3e218_space lin3e218_limit lin3e218_zero lin3e218_return lin3e360_range lin3e361_train lin3e480_early lin3e360_pair lin3e360_gap lin3e365_bound lin3e137_cnt lin3e219_value lin3e221_blocks lin3e221_loop lin3e368_origin lin3e92_inv lin3e227_relay lin3e370_prime lin3h04_relay lin3h05_value lin3e224_merge lin3e225_path lin3e225_born lin3e225_resume lin3e226_space lin3e231_rear lin3e25_body lin3e20_zone lin3h05_relay lin3e354_exit lin3e354_rear lin3e35_kap lin3e9_inv lin3e532_budget lin3e93_sweep lin3h07_width lin3h21_exact lin3h21_width lin3h04_contact lin3h04_return lin3h03_start lin3h03_near lin3e483_back lin3e484_both lin3e483_uniform lin3e354_birth lin3e499_contact lin3e498_band lin3e494_front lin3e494_place lin3e502_tower lin3e231_size lin3e225_short lin3e225_contact lin3e360_open lin3e228_loop lin3e493_land lin3e223_return lin3e223_cycle lin3e224_class lin3e221_place lin3e223_place lin3i26_chain lin3i26_tests.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma incoming_limit_band ka d y :
 (3<=ka)%nat -> highBand ka d -> (Z.of_nat y<=120*p4 (qHigh ka))%Z ->
 (Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka))%Z.
Proof.
 intros K (_ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (A_big _ R) as P.
 pose proof (lvk2_K ka K) as H.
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
Lemma incoming_mod3 ka d y :
 (3<=ka)%nat -> (d mod 4=3)%Z -> highBand ka d ->
 (Z.of_nat (upperMass ka d y) mod 4=(Z.of_nat y+2) mod 4)%Z.
Proof.
 intros K M H.
 assert (A:(0<=d)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 H)).
 pose proof (OGPE_R _ (regP2 ka K)) as O. fold (upperP ka) in O.
 assert (D:(Z.of_nat (upperP ka) mod 4=0)%Z) by
  (change (Z.of_nat (PL ka 1) mod 4=0)%Z;destruct (PL_mod4 ka 0);lia).
 unfold upperMass. cbv zeta. rewrite Z2Nat.id by lia. lia.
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
Theorem early_exact3 n Fb g r src :
 let ka:=S (S n)+2 in
 8<=i0K ka ->
 lin3e218_space.ample (lin3e218_return.depth n) g ->
 irr_started n Fb g r src ->
 exists e b Y Hh,
 let z:=lin3e218_return.depth n in let V:=contactV n e b Y in
 let m:=count0 z V (contactB n e b Y) in
 ((0<=V)%Z /\ (Z.of_nat m<=110*p4 z)%Z /\ (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z /\
  (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) /\
  (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z) /\
 (3*p4 z<=Z.of_nat m)%Z /\
 src -[tm]->+ contactOut n e b Y (from_index (S n) Fb 9) (Z.to_N (lin3e484_both.amount ka 7)) Hh r.
Proof.
 intros ka J8 Room (x & y & V & u & c & v & Yb & X & W & U & Bc & C4 & (Lo & Hi) & Run).
 fold ka in Yb,X,U,Bc,Lo,Hi,Run.
 assert (H:3<=ka) by (unfold ka;lia). assert (J:6<=i0K ka) by lia.
 set (p:=P0K ka) in *.
 assert (Fund:(64*p4 (baseE ka)<=Z.of_nat v)%Z).
 { pose proof (compare_p4 (S (S (S (baseE ka)))) (S (tsize p))
     ltac:(unfold baseE,tsize,p;lia)) as T.
   rewrite !fourS in T. rewrite fourS in Lo. lia. }
 destruct (early_descent ka 5 v H J Fund)
   as (j & s & b & Bj & Cj & (S1 & S1b) & (Eb & Lb) & T).
 pose proof (left_ceiling ka 5 j v H J Cj) as Ceil.
 assert (Bb:(Z.of_nat b<=3*p4 (S (tsize p)))%Z) by (fold ka p;lia).
 pose proof (proj1 (early_bounds ka 5 j H J Bj)) as L. rewrite <-S1 in L.
 destruct (retreat ka 5 j s H ltac:(lia) Bj S1 L)
   as (j2 & e & t & Bj2 & Cj2 & _ & Et & _ & Se & Path).
 pose proof (PZ ka H) as Pg. pose proof (lZ ka H) as Lg.
 destruct (irr_rear3 n g x y V u c r ltac:(fold ka;lia) Yb X W U C4 Room)
   as (Y & Hh & (Y0 & Y1) & Sl & Sl2 & Rear & Hg).
 fold ka in Y0,Y1.
 assert (I7:N.of_nat t=Z.to_N (lin3e484_both.amount ka 7)).
 { rewrite (proj1 (pre_amount ka 7 H ltac:(lia))).
   rewrite (birth_round (P0K ka) _ ltac:(lia) Bj2) in Et.
   change (5+2) with 7 in Et.
   change (Z.of_nat t=early_amount ka 7) in Et. rewrite <-Et. lia. }
 set (X0:=N.of_nat t).
 set (l:=from_index (S n) Fb 9).
 assert (Bs:(p4 (S (PK ka))+12*Z.of_nat (sizeE (PK ka))<=Z.of_nat b<=3*p4 (S (countT ka)))%Z).
 { split;[|exact Bb].
   replace (baseE ka) with (S (PK ka)) in Lb by (unfold baseE,PK;lia).
   pose proof (lin3e38_lvk.p4_lin (S (PK ka)) ltac:(unfold PK;lia)) as Lin.
   rewrite <-p4_eq in Lin. unfold sizeE,tailSize. lia. }
 destruct (short_contact n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as ((Res & _) & Cont).
 fold ka in Cont.
 set (m:=count0 (lin3e218_return.depth n) (contactV n e b Y) (contactB n e b Y)).
 assert (M:(3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z).
 { destruct (contact_floor ka e b H Se ltac:(lia)) as (_ & Fl).
   pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
   unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
   change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
   assert (K5:5<=lin3e218_return.depth n) by (unfold lin3e218_return.depth,lin3e203_parent.sizeV;lia).
   pose proof (lin3e38_lvk.p4_lin _ K5) as Up. rewrite <-p4_eq in Up.
   unfold m,count0,bias,normal,width0. cbn [baseF tlen tc length]. lia. }
 exists e,b,Y,Hh. cbv zeta. fold m. split.
 { pose proof (contact_value n e b Y Hh l X0 r Se Bs (conj Y0 Y1) Sl) as Vp.
   split;[exact Vp|]. split;[|split;[exact Res|split;[exact Sl2|]]].
   - exact (contact_count n e b Y Se (proj2 Bs) Y1 Vp).
   - destruct (contact_floor ka e b H Se ltac:(lia)) as (_ & Fl).
     pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
     unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn.
     change (4*p4 (lin3e218_return.depth n)<=credit (lin3e218_return.depth n) (contactV n e b Y))%Z in Gn.
     pose proof (lin3e213_contact.base_range (width0 (lin3e218_return.depth n))) as Br.
     pose proof (four_pos (lin3e218_return.depth n)) as P4.
     unfold residue0,free0. clear - Gn Br P4 Hg. lia. }
 split;[exact M|]. rewrite <-I7. fold X0.
 eapply progress_trans;[exact Run|].
 rewrite take_pair by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 eapply progress_trans;[exact (T _ _)|].
 rewrite seven_pair.
 eapply progress_trans;[exact (Path l b _)|].
 rewrite Rear.
 unfold btoks in Cont. cbn [flat_map app] in Cont. unfold X0 in Cont. rewrite Nat2N.id in Cont. exact Cont.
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
 from_index (S n) Fb 9 = openStack (level n) (from_index (S n) Fb 25).
Proof.
 unfold from_index.
 replace (cntA (S n) false-9) with (16+(cntA (S n) false-25))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
Theorem open_from_contact n Fb g r src e b Y Hh :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 let V:=contactV n e b Y in let m:=count0 z V (contactB n e b Y) in
 8<=ka<=17 -> lin3e25_body.Fin r -> lin3e218_space.ample (exitSize n) g ->
 (0<=V)%Z -> (Z.of_nat m<=110*p4 z)%Z -> (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z ->
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) ->
 (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z -> (3*p4 z<=Z.of_nat m)%Z ->
 src -[tm]->+ lin3e494_place.returned ka 7 0 (from_index (S n) Fb 9) m (frozen0 z (residue0 z V Hh) r) ->
 irr_tagged3 n Fb g r src.
Proof.
 intros ka z0 V0 m0 (K8 & K17) Rf Big Vp Mup Res Sl2 Up M Run.
 subst m0 V0 z0.
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (exit_scale n) as (_ & _ & Es).
 set (z:=lin3e218_return.depth n) in *.
 set (V:=contactV n e b Y) in *.
 set (m:=count0 z V (contactB n e b Y)) in *.
 set (G:=residue0 z V Hh) in *.
 set (R:=frozen0 z G r) in *.
 destruct (open_tests ka ltac:(lia)) as (T1 & T2 & _ & R4).
 pose proof (proj2 (window17 ka ltac:(lia)) K17) as W17.
 pose proof (window_checks ka 17 2 2 K W17) as C.
 destruct (C 0 ltac:(lia)) as (G1 & _). destruct (C 1 ltac:(lia)) as (G2 & _).
 change (17+8*0) with 17 in G1. change (2+2*0) with 2 in G1.
 change (17+8*1) with 25 in G2. change (2+2*1) with 4 in G2.
 destruct (early_data ka 9 2 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & [A0 _] & Cap9 & _).
 assert (Rm:(0<=remT ka 9 2)%Z) by lia.
 pose proof (lin3h04_relay.placed_gap n 9 m M Rm) as Wb. fold ka z in Wb.
 pose proof (placed_cap_exp n m Mup
   (small_rem_exp ka 9 K ltac:(unfold lin3e92_inv.expOK;lia) Cap9)) as Wcap. fold ka z in Wcap.
 set (l:=from_index (S n) Fb 25).
 assert (Z1:S (S (sizeM ka))<=z)
   by (unfold z,lin3e218_return.depth,lin3e216_five.height,lin3e203_parent.sizeV,sizeM,PEof,ka;lia).
 destruct (open_chain ka m l R z 6 6 (openH ka) ltac:(lia) Z1 (deep_upper n)
   (train_funds n m M) Wb (open_width ka 6 ltac:(lia) ltac:(lia)) T1
   (open_width ka 6 ltac:(lia) ltac:(lia)) T2 (open_height ka ltac:(lia)) (open_window ka ltac:(lia)))
   as (s & x & u & v & rho & aa & C1 & C2 & (Ylo & Yeq) & YW & Bd & Z0 & Resid & Chain).
 cbv zeta in C1,C2,Ylo,Yeq,YW,Bd,Z0,Resid,Chain.
 set (y:=upperRemainder ka s (cycleRear ka 9 0 (gapAfter ka 9 0 m))) in *.
 set (dd:=balanced ka (remT ka 9 2)) in *.
 assert (Yup:(Z.of_nat y<=120*p4 z)%Z) by lia.
 assert (M4:(dd mod 4=3)%Z).
 { pose proof (Resid 1 ltac:(pose proof (open_width ka 6 ltac:(lia) ltac:(lia));lia)) as Q.
   rewrite R4 in Q. exact Q. }
 destruct (high_width_band n dd y rho aa l (stripe ka 23 4) (bigToken u v) G r Bd Z0 (conj Ylo Yup) Res)
   as (Rdy & Dd & A1 & t & cost & Wd & h & J & Len & Vv & Gh & Width & Run4 & Ret).
 assert (C4:cost<=4) by (destruct J as (? & ? & ? & ? & _ & _ & C4 & _);exact C4).
 pose proof (exit_funds2 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;lia) Big) C4 Gh) as Funds.
 pose proof (stop_limit_band n _ _ _ _ _ Bd Yup J) as Z9.
 destruct (exit_width n _ Wd h Dd Len Vv ltac:(lia)
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
   as (y2 & b2 & End & Token & Price & Bound & Sum).
 match type of Price with (_=_-?cc)%Z => assert (Cost:(cc<=16*p4 (exitSize n))%Z) end.
 { pose proof (four_pos (exitSize n)) as P4.
   destruct (exit_width n _ Wd (Z.to_nat (32*p4 (exitSize n))) Dd Len Vv ltac:(lia)
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
    as (y3 & b3 & _ & _ & Pr3 & Bd3 & _). lia. }
 pose proof (exit_funds3 n V Hh cost h Vp
   (Sl2 (exitSize n) ltac:(unfold z,lin3e218_return.depth in Es;lia) Big) C4 Gh) as Funds3.
 assert (I12:i0K ka+3<=2*12).
 { unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
 assert (F2:fitsK ka (basePair ka 12+10)).
 { destruct W17 as (_ & _ & B17). unfold fitsK,basePair,PbK.
   unfold lin3e224_margin.margin,lin3e221_next.smallIndex,pK in B17. lia. }
 assert (CN:25<=cntA (S n) false /\ cntA (S n) true=cntA (S n) false-1)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 assert (SB:stripe ka 23 4=blocks ka 23 4).
 { eapply stripe_blocks;[exact K|lia|exact F2|unfold basePair;lia]. }
 assert (LE:l=pending (level n) (cntA (S n) true) 12 (Lres (S n) Fb)).
 { unfold l,pending,from_index. replace (cntA (S n) true-2*12) with (cntA (S n) false-25) by lia.
   reflexivity. }
 destruct (lin3e231_rear.start_exact n (cntA (S n) true) 12 17 2 _ (Lres (S n) Fb) b2 y2 r u v
   ltac:(change (level n) with ka;exact I12) eq_refl
   ltac:(pose proof (kL_ge (S n));unfold fourMore,cntA;destruct (Nat.even (S n));lia) F2 (le_n _)
   G1 G2 C2 (proj1 Token) Rf) as (Rt & mid & dst2 & w2 & Tl & _ & P1 & P2 & Rel).
 change (17+6) with 23 in P1. change (twoExtra 2) with 4 in P1.
 rewrite <-LE in P1. change (level n) with ka in P1. rewrite <-SB in P1.
 exists y2,b2,Rt,dst2. exists e. exists b,Y,Hh,s. cbv zeta. fold z V m. change (level n) with ka.
 unfold remainderAt. fold y.
 split;[exact Token|]. split;[exact Bound|]. split.
 { pose proof (lin3e226_descent.train_floor _ _ _ (parent_range n _ Dd)) as Tf.
   pose proof (charge_floor (childP n) cost ltac:(destruct (exit_scale n) as (P1' & _);unfold childP in *;lia)) as Cf.
   pose proof (four_pos (S (exitSize n))) as P4.
   unfold lin3e226_descent.exitCost in Price. fold G in Up. clear - Tf Cf P4 Price Gh Up. lia. }
 split.
 { pose proof (incoming_mod3 ka dd y K M4 Bd) as Mass.
   assert (Pos:0<G) by (pose proof (four_pos z);lia).
   destruct J as (? & ? & ? & ? & _ & Born & _).
   pose proof (after_fee z V Hh cost h Born Pos Gh) as Gap.
   rewrite Width in Sum. change (level n) with ka in *. clearbody y. clear - Sum Mass Gap. lia. }
 split.
 { intros res Le0 Am.
   pose proof (Sl2 res ltac:(unfold z,lin3e218_return.depth in Es;lia) Am) as Sl3.
   pose proof (compare_p4 _ _ Le0) as Cp. pose proof (four_pos (exitSize n)) as P4.
   assert (Pw:(0<=lin3e203_ret.power (exitSize n))%Z) by (unfold lin3e203_ret.power;apply Z.pow_nonneg;lia).
   unfold lin3e532_budget.creditAt,lin3e218_space.slack in *. clear - Sl3 Cp P4 Pw Funds3 Cost Price. lia. }
 split;[exact Tl|]. split.
 - eapply progress_trans;[exact Run|].
   rewrite peel_open. change (level n) with ka.
   eapply progress_trans;[exact Chain|].
   eapply progress_trans;[exact Run4|]. eapply progress_trans;[exact Ret|].
   eapply progress_trans;[exact End|]. eapply progress_trans;[exact P1|exact P2].
 - destruct Rel as (a1 & a2 & a3 & a4 & a5 & Ex).
   split;[unfold firstIndex,origin;change (level n) with ka in *;lia|].
   split;[exact a2|]. split;[unfold relayIndex,firstIndex,origin;lia|].
   exact (conj a4 (conj a5 Ex)).
Qed.
Theorem irr_open n Fb g r src :
 let ka:=S (S n)+2 in
 8<=i0K ka -> ka<=17 -> lin3e25_body.Fin r ->
 lin3e218_space.ample (exitSize n) g ->
 irr_started n Fb g r src -> irr_tagged3 n Fb g r src.
Proof.
 intros ka J8 K17 Rf Big Start.
 assert (K12:12<=ka).
 { unfold i0K in J8. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
 destruct (exit_scale n) as (_ & _ & Es).
 assert (Room:lin3e218_space.ample (lin3e218_return.depth n) g).
 { pose proof (compare_p4 _ _ (proj1 Es)). unfold lin3e218_space.ample in *. lia. }
 destruct (early_exact3 n Fb g r src J8 Room Start)
   as (e & b & Y & Hh & (Vp & Mup & Res & Sl2 & Up) & M & Run).
 exact (open_from_contact n Fb g r src e b Y Hh ltac:(fold ka;lia) Rf Big Vp Mup Res Sl2 Up M Run).
Qed.
Theorem irr_open_low n Fb g r src :
 let ka:=S (S n)+2 in
 8<=ka<=11 -> lin3e25_body.Fin r ->
 lin3e218_space.ample (exitSize n) g ->
 irr_started n Fb g r src -> irr_tagged3 n Fb g r src.
Proof.
 intros ka K811 Rf Big Start.
 assert (K:3<=ka) by lia.
 destruct (fits_open ka ltac:(lia)) as (_ & F9).
 assert (I:i0K ka+(7-i0K ka)=7 /\ 7-i0K ka<=1).
 { unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
 destruct I as (I & A).
 destruct (exit_scale n) as (_ & _ & Es).
 assert (Room:lin3e218_space.ample (lin3e218_return.depth n) g).
 { pose proof (compare_p4 _ _ (proj1 Es)). unfold lin3e218_space.ample in *. lia. }
 destruct (irr_exact3 n Fb g r src (7-i0K ka) 9 I A F9 ltac:(lia) Room Start)
   as (e & b & Y & Hh & (Vp & Mup & Res & Sl2 & Up) & c & Run & M & S0).
 apply (open_from_contact n Fb g r src e b Y Hh ltac:(fold ka;lia) Rf Big Vp Mup Res Sl2 Up M).
 destruct S0 as (_ & _ & _ & _ & ->). change (level n) with ka in Run.
 assert (C9:9<=cntA (S n) false /\ cntA (S n) true=cntA (S n) false-1)
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 assert (Pb:pairBase ka true 4=7-i0K ka) by (unfold pairBase,firstIndex,origin;lia).
 rewrite Pb in Run.
 unfold walking,i4K in Run. rewrite I in Run.
 rewrite <-(stripe_blocks ka 7 0 9 K ltac:(lia) F9 ltac:(lia)) in Run.
 unfold restAt,firstIndex,origin in Run.
 replace (cntA (S n) true-2*4) with (cntA (S n) false-9) in Run by lia.
 exact Run.
Qed.
Theorem open_entry n u Fb gd g r src :
 let ka:=S (S n)+2 in
 Nat.even n=false -> 8<=ka<=17 ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 lin3e201_law.needed (t0 n)<=g -> roomV (t0 n) g ->
 lin3e218_space.ample (exitSize n) g -> lin3e25_body.Fin r ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 irr_tagged3 n Fb g r src.
Proof.
 intros ka Odd K D F Gr Big Rf B.
 pose proof (irr_start n u Fb gd g r src Odd D F Gr B) as Start.
 destruct (le_dec ka 11) as [L|L].
 - exact (irr_open_low n Fb g r src ltac:(fold ka;lia) Rf Big Start).
 - apply (irr_open n Fb g r src);[|fold ka;lia|exact Rf|exact Big|exact Start].
   fold ka. unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia.
Qed.
