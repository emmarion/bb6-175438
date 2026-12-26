(* lin3xs6_z_v13_slot: lin3v13_slot WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v13_slot. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e331_unit lin3e35_hcr lin3e39_sz lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e722_place lin3e723_intro lin3e723_train lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e734_frozen lin3xs6_z_e734_frozen lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_bottom lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3v11_tie lin3xs6_z_v11_tie.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e105_skel lin3e111_int lin3e111_marg lin3e331_unit lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e39_sz lin3e105_skel lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e722_place lin3e723_intro lin3e723_train lin3e734_frozen lin3xs6_z_e734_frozen lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f23_bottom lin3e714_step lin3xs6_z_e714_step lin3e131_foldw lin3e136_foldv lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3e727_six lin3xs6_z_e727_six lin3v11_tie lin3xs6_z_v11_tie.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v13_slot.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma rejoin_any r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> (BQ q<=X)%Z -> 2<=q ->
 margin r X KV h q 3 s -> (BQ q<=Z.of_N g)%Z -> (Z.of_N g+17<=224*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R Y D Q F A B.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=3) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X0 & V & W).
 exists d. split;[exact X0|]. split.
 - eapply vmk_sk;[exact X0|exact F|]. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*X))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*X))%Z.
   lin3xs6_rel.resc.
Qed.
Lemma bottom_wordV mg P (G g:N) q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 stateG mg P (FV,3) (S q) s ->
 exists obj len e,StepM s obj len e /\
  stateG (mg+1) (Pnx P) (F1,3) (q+2*P+7) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L D4 ([Ga Gb] & Gr) Pb Ch Rb Q Lim H. unfold stateG in *. cbn [fst snd fK sH] in *.
 pose proof (lift_any mg (p4 P) (Pnx P) KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X1.
 pose proof (small_cost P (S q) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (rejoin_any (mg+1) (p4 (Pnx P)) 1 (S q) s G ltac:(unfold rOK in R1;lia) X1 ltac:(lia) ltac:(lia)
   H1 ltac:(lia) ltac:(lia)) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (word_from_E (mg+1) P g (S q) a R1 L D4 Pb Ch Rb ltac:(lia) ltac:(lia) H2) as (y & It & End).
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists y.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ Mk') (vitemVM_ok _ _ _ It))|].
 split;[replace (q+2*P+7) with (S q+2*P+6) by lia;exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Lemma train_V r P q s :
 (1<=r)%Z -> 128<=P -> 64<=q -> q+P+1<=limit P -> margin r (p4 P) KV 1 (S q) 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ funding r false P (q+P+1) 2 d.
Proof.
 intros R0 L Q U H.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct G as [Ga Gb]. pose proof (big_price P L) as Y.
 pose proof (small_cost P (S q) L ltac:(unfold limit in U;lia)) as S0.
 destruct (rejoin_any r (p4 P) 1 (S q) s (sixGap P) R0 Y S0 ltac:(lia) H ltac:(lia) ltac:(lia)) as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. fold (sixGap P) in E.
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six r P KE 1 P ltac:(lia) L ltac:(discriminate) (le_n _) (S q) a ltac:(lia) ltac:(lia) V).
Qed.
Lemma bottom_feeV mg P y q s :
 rOK mg -> 128<=P -> feeRange P y ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 stateG mg P (FV,3) (S q) s ->
 exists obj len e,StepM s obj len e /\
  margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+4) (rN y) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L [Ya Yb] Q Lim H. unfold stateG in H. cbn [fst snd fK sH] in H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 destruct (train_V mg P q s R1 L Q64 ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 cbn [initialK initialH] in E.
 destruct (bank_end (mg+1) (p4 (Pnx P)) KE 1 (q+P+1) a y KV 1 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl) as (b & O & F).
 replace (3+(q+P+1)) with (q+P+4) in F by lia.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists b.
 split;[exact (fullM_motion _ _ _ _ O')|]. split;[exact F|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)). reflexivity.
Qed.
Lemma bottom_pairV mg P y g q s :
 rOK mg -> 128<=P -> pairOK P y g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 stateG mg P (FV,3) (S q) s ->
 exists obj len e,StepM s obj len e /\
  frontS (mg+1) (Pnx P) F1 (q+P+4+PEof P) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H. unfold stateG in H. cbn [fst snd fK sH] in H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 destruct (train_V mg P q s R1 L Q64 ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 destruct (bank_end (mg+1) (p4 (Pnx P)) KE 1 (q+P+1) a y KV 1 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (b & O & F).
 rewrite Yr in F. replace (3+(q+P+1)) with (q+P+4) in F by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:wideEnough P (q+P+4)) by (unfold wideEnough;lia).
 destruct (variable_B (mg+1) P (q+P+4) b g ltac:(lia) Ch WE Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O') (vobjXM_ok _ _ _ X))|].
 split;[exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),frozen_view. reflexivity.
Qed.
Theorem bottom_linkV mg P v q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 stateG mg P (FV,3) (S q) s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\ q<=q'+1 /\ q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L G Q Lim H. destruct v as [[[n G0] a] b].
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L1.
 unfold botOKG,botG,slotRuns in *. destruct a as [y|],b as [g|];cbn [runsA runsB].
 - destruct G as (_ & -> & W).
   destruct (bottom_pairV mg P y g q s R0 L W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|].
   split;[lia|]. split;[unfold PEof;lia|exact D].
 - destruct G as (_ & _ & -> & Ya).
   destruct (bottom_feeV mg P y q s R0 L Ya Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e,(q+P+4). split;[exact Run|].
   split;[exact M|]. split;[lia|]. split;[lia|exact D].
 - destruct G as (_ & D4 & Ga & Pb & Ch & Rb).
   destruct (bottom_wordV mg P G0 g q s R0 R1 L D4 Ga Pb Ch Rb Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
 - destruct G as (Gap & _).
   pose proof (lift_any mg (p4 P) (Pnx P) _ _ (S q) _ s R0 (p4_nonneg P) ltac:(lia) H) as H1.
   destruct (gaps_G (mg+1) (Pnx P) (FV,3) [G0] (S q) s R1 ltac:(unfold Pnx;lia)
     (Forall_cons _ Gap (Forall_nil _)) ltac:(unfold Pnx in Q;lia) ltac:(cbn [length];lia)
     ltac:(left;reflexivity) H1) as (e & E & M).
   cbn [length] in M.
   do 2 eexists. exists e. eexists. split;[exact (trainM_ok _ _ _ E)|]. split;[exact M|].
   split;[cbn [gapAdjG fst];lia|]. split;[cbn [gapAdjG fst];lia|].
   intro T. rewrite trailRuns_den,markers. reflexivity.
Qed.
