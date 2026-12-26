From BusyCoq Require TM.
From L3 Require lin3e38_win lin3e498_num lin3e498_short lin3h07_young lin3h09_side lin3x06_young.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e92_crossz.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e202_path lin3e216_room lin3e226_descent lin3e213_train lin3e36_res lin3e203_ret lin3e213_pair lin3e83_law lin3e203_parent lin3e201_apply lin3e201_law lin3e216_five lin3e218_space lin3e218_zero lin3e218_return lin3e221_loop lin3e92_inv lin3e370_prime lin3h04_relay lin3e225_path lin3e226_space lin3e227_start lin3b2_rle lin3e25_body lin3e20_zone lin3h05_relay lin3e354_exit lin3e354_rear lin3e35_kap lin3e532_budget lin3e93_sweep lin3h07_width lin3h04_contact lin3h03_start lin3e498_cross lin3e494_front lin3e494_place lin3e495_res lin3e492_quick lin3e225_contact lin3e360_open lin3e493_land lin3e223_return lin3e223_cycle lin3e224_class lin3e221_place lin3e223_place lin3h21_width lin3i26_tests lin3i26_chain lin3i26_open.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition widthY ka := if ka =? 22 then ka+8 else if ka =? 23 then ka+10 else ka+9.
Definition youngTest ka :=
 (next_test_at ka 9 2 6 && next_test_at ka 17 4 6 &&
 (let '(a,b):=lin3e498_short.high_test ka 9 0 (widthY ka) in a && b) && (upper_res ka 9 0 1 =? 3)%Z)%bool.
Lemma tests26 ka : 20<=ka<=26 ->
 next_test_at ka 9 2 6=true /\ next_test_at ka 17 4 6=true /\
 lin3e498_short.high_test ka 9 0 (widthY ka)=(true,true) /\ upper_res ka 9 0 1=3%Z.
Proof.
 intro K. assert (A:forallb youngTest (seq 20 7)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in A. specialize (A ka ltac:(apply in_seq;lia)).
 unfold youngTest in A. destruct (lin3e498_short.high_test ka 9 0 (widthY ka)) as [a b].
 rewrite !Bool.andb_true_iff in A. destruct A as (((A1 & A2) & A3 & A4) & A5).
 subst a b. split;[exact A1|]. split;[exact A2|]. split;[reflexivity|].
 apply Z.eqb_eq. exact A5.
Qed.
Lemma height26 ka : 20<=ka -> 2*S (widthY ka)<=P0K ka.
Proof.
 intro K. pose proof (lin3e92_crossz.pK_big ka ltac:(lia)). unfold pK,widthY in *.
 destruct (ka =? 22);[lia|]. destruct (ka =? 23);lia.
Qed.
Lemma window26 ka : 20<=ka<=26 ->
 lin3e498_cross.highWindow ka (widthY ka) (ka+5) (upper_res ka 9 0 (S (widthY ka))).
Proof.
 intro K. apply (proj1 (lin3e498_num.high_numeric ka 9 0 (widthY ka) ltac:(lia)
   ltac:(unfold upperP,widthY;pose proof (lin3e38_win.P2_ka ka ltac:(lia));destruct (ka =? 22);[lia|];destruct (ka =? 23);lia))).
 exact (proj1 (proj2 (proj2 (tests26 ka K)))).
Qed.
Definition irr_taggedY n Fb g r src :=
 let ka:=level n in let z:=lin3e218_return.depth n in
 exists y b Rt dst e b0 Y Hh s,
 let V:=contactV n e b0 Y in let m:=count0 z V (contactB n e b0 Y) in
 let y1:=remainderAt ka 9 0 (gapAfter ka 9 0 m) s in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z /\ (16*p4 (exitSize n)<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(Z.of_nat y1+Z.of_nat Hh) mod 4)%Z /\
 (forall res, exitSize n<=res -> lin3e218_space.ample res g ->
   lin3e532_budget.creditAt res (exitSize n) b) /\
 tailAt n b r=den Rt 0inf /\ src -[tm]->+ dst /\
 lin3h07_young.freeAtT n Fb Rt 0 (zStart ka y) dst.
Lemma tagged_young n Fb g r src : level n<=17 -> irr_tagged3 n Fb g r src -> irr_taggedY n Fb g r src.
Proof.
 intros L (y & b & Rt & dst & e & b0 & Y & Hh & s & A1 & A2 & A3 & A4 & A5 & A6 & A7).
 exists y,b,Rt,dst. exists e. exists b0,Y,Hh,s. cbv zeta in *.
 refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 _)))))).
 unfold lin3h07_young.freeAtT.
 rewrite (proj2 (Nat.ltb_ge _ _) (proj2 (lin3h07_young.correct_dateT (level n) 0) ltac:(lia))). exact A7.
Qed.
Theorem open_from_contactY n Fb g r src e b Y Hh :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 let V:=contactV n e b Y in let m:=count0 z V (contactB n e b Y) in
 20<=ka<=26 -> lin3e25_body.Fin r -> lin3e218_space.ample (exitSize n) g ->
 (0<=V)%Z -> (Z.of_nat m<=110*p4 z)%Z -> (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z ->
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
    lin3e218_space.slack z2 Hh) ->
 (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z -> (3*p4 z<=Z.of_nat m)%Z ->
 src -[tm]->+ lin3e494_place.returned ka 7 0 (from_index (S n) Fb 9) m (frozen0 z (residue0 z V Hh) r) ->
 irr_taggedY n Fb g r src.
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
 destruct (tests26 ka ltac:(lia)) as (T1 & T2 & _ & R4).
 destruct (early_data ka 9 2 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & [A0 _] & Cap9 & _).
 assert (Rm:(0<=remT ka 9 2)%Z) by lia.
 pose proof (lin3h04_relay.placed_gap n 9 m M Rm) as Wb. fold ka z in Wb.
 pose proof (placed_cap_exp n m Mup
   (small_rem_exp ka 9 K ltac:(unfold lin3e92_inv.expOK;lia) Cap9)) as Wcap. fold ka z in Wcap.
 set (l:=from_index (S n) Fb 25).
 assert (Z1:S (S (sizeM ka))<=z)
   by (unfold z,lin3e218_return.depth,lin3e216_five.height,lin3e203_parent.sizeV,sizeM,PEof,ka;lia).
 destruct (open_chain ka m l R z 6 6 (widthY ka) ltac:(lia) Z1 (deep_upper n)
   (train_funds n m M) Wb (open_width ka 6 ltac:(lia) ltac:(lia)) T1
   (open_width ka 6 ltac:(lia) ltac:(lia)) T2 (height26 ka ltac:(lia)) (window26 ka ltac:(lia)))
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
 destruct (lin3x06_young.start_young n Fb b2 y2 r u v ltac:(change (level n) with ka;lia) C2 (proj1 Token) Rf)
   as (Rt & dst2 & Tl & P1 & Rel). change (level n) with ka in P1.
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
   eapply progress_trans;[exact End|exact P1].
 - exact Rel.
Qed.
Theorem irr_openY n Fb g r src :
 let ka:=S (S n)+2 in
 8<=i0K ka -> 20<=ka<=26 -> lin3e25_body.Fin r ->
 lin3e218_space.ample (exitSize n) g ->
 irr_started n Fb g r src -> irr_taggedY n Fb g r src.
Proof.
 intros ka J8 K17 Rf Big Start.
 destruct (exit_scale n) as (_ & _ & Es).
 assert (Room:lin3e218_space.ample (lin3e218_return.depth n) g).
 { pose proof (compare_p4 _ _ (proj1 Es)). unfold lin3e218_space.ample in *. lia. }
 destruct (early_exact3 n Fb g r src J8 Room Start)
   as (e & b & Y & Hh & (Vp & Mup & Res & Sl2 & Up) & M & Run).
 exact (open_from_contactY n Fb g r src e b Y Hh ltac:(fold ka;lia) Rf Big Vp Mup Res Sl2 Up M Run).
Qed.
Theorem open_entryY n u Fb gd g r src :
 let ka:=S (S n)+2 in
 Nat.even n=false -> 8<=ka<=17 \/ 20<=ka<=26 ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 lin3e201_law.needed (t0 n)<=g -> roomV (t0 n) g ->
 lin3e218_space.ample (exitSize n) g -> lin3e25_body.Fin r ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 irr_taggedY n Fb g r src.
Proof.
 intros ka Odd [K|K] D F Gr Big Rf B.
 - apply tagged_young;[change (level n) with ka;lia|]. exact (open_entry n u Fb gd g r src Odd K D F Gr Big Rf B).
 - pose proof (irr_start n u Fb gd g r src Odd D F Gr B) as Start.
   apply (irr_openY n Fb g r src);[|fold ka;lia|exact Rf|exact Big|exact Start].
   fold ka. unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia.
Qed.
Theorem open_far26 n u Fb gd g res r src :
 let ka:=S (S n)+2 in let e:=exitSize n in
 Nat.even n=false -> 8<=ka<=17 \/ 20<=ka<=26 ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 lin3e201_law.needed (t0 n)<=g -> roomV (t0 n) g ->
 lin3e218_space.ample (exitSize n) g -> lin3e25_body.Fin r ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 exitSize n<=res -> lin3e218_space.ample res g ->
 exists c y b, src -[tm]->+ c /\
 (p4 e<=Z.of_nat y<=16*p4 e)%Z /\ (16*p4 e<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\ lin3e532_budget.creditAt res e b /\
 lin3h09_side.irrFar n Fb true e b r 0 (zStart (level n) y) c.
Proof.
 intros ka e Odd K D F Gr Big Rf B Le Am.
 destruct (open_entryY n u Fb gd g r src Odd K D F Gr Big Rf B)
   as (y & b & Rt & dst & e0 & b0 & Y & Hh & s & Yb & Bb & Ub & _ & Cr & T & Run & Relay).
 exists dst,y,b. split;[exact Run|]. split;[exact Yb|]. split;[exact Bb|]. split;[exact Ub|].
 split;[exact (Cr res Le Am)|]. split;[exact Rf|]. exists Rt. split;[exact T|].
 exact Relay.
Qed.
