(* lin3xs6_z_i44_link: lin3i44_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i44_link. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e17_val lin3e20_zone lin3e331_unit lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3i03_link lin3xs6_z_i03_link lin3i03_meter lin3i03_word lin3xs6_z_i03_word lin3i42_link lin3xs6_z_i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e331_unit lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3e714_step lin3xs6_z_e714_step lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3i03_link lin3xs6_z_i03_link lin3i03_word lin3xs6_z_i03_word.
From L3 Require Import lin3i44_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Lemma bottom_feeG mg P (f:bool) y q s :
 rOK mg -> 128<=P -> feeRange P y ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\
  margin (mg+1) (p4 (Pnx P)) (if f then KE else KV) 1 (q+P+(if f then 3 else 4)) (rN y) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L [Ya Yb] Q Lim H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 destruct (whole_train mg f P q s R1 L Q64 ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 assert (Fin:exists b,vend a true y=Some b /\
   margin (mg+1) (p4 (Pnx P)) (if f then KE else KV) 1 (q+P+(if f then 3 else 4)) (rN y) b).
 { destruct f;cbn [initialK initialH] in E.
   - destruct (bank_end (mg+1) (p4 (Pnx P)) K1 0 (q+P+1) a y KE 1 (2+(q+P+1))
       ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl) as (b & O & F).
     exists b. split;[exact O|]. replace (q+P+3) with (2+(q+P+1)) by lia. exact F.
   - destruct (bank_end (mg+1) (p4 (Pnx P)) KE 1 (q+P+1) a y KV 1 (3+(q+P+1))
       ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl) as (b & O & F).
     exists b. split;[exact O|]. replace (q+P+4) with (3+(q+P+1)) by lia. exact F. }
 destruct Fin as (b & O & F).
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists b.
 split;[exact (fullM_motion _ _ _ _ O')|]. split;[exact F|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)). reflexivity.
Qed.
Theorem bottom_linkG mg P f v q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P f v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG f v) q' e /\ q<=q'+1 /\ q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L G Q Lim H. destruct v as [[[n G0] a] b].
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L1.
 unfold botOKG,botG,slotRuns in *. destruct a as [y|],b as [g|];cbn [runsA runsB].
 - destruct G as (-> & -> & W).
   destruct (bottom_pairS mg P y g q s R0 L W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|].
   split;[lia|]. split;[unfold PEof;lia|exact D].
 - destruct G as (Fb & Fk & -> & Ya). destruct f as [fr b]. cbn [fst snd] in *. subst b.
   set (fb:=match fr with F1=>true | _=>false end).
   assert (Hf:funding mg fb P q 3 s) by (unfold fb,stateG in *;cbn [fst snd] in H;destruct fr;[exact H|exact H|congruence]).
   destruct (bottom_feeG mg P fb y q s R0 L Ya Q Lim Hf) as (o & l & e & Run & M & D).
   exists o,l,e,(q+P+(if fb then 3 else 4)). split;[exact Run|].
   split;[unfold stateG,fb in *;cbn [fst snd];destruct fr;[exact M|exact M|congruence]|].
   split;[lia|]. split;[destruct fb;lia|exact D].
 - destruct G as (-> & D4 & Ga & Pb & Ch & Rb).
   destruct (bottom_wordS mg P G0 g q s R0 R1 L D4 Ga Pb Ch Rb Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
 - destruct G as (Gap & Ok).
   pose proof (lift_any mg (p4 P) (Pnx P) _ _ q _ s R0 (p4_nonneg P) ltac:(lia) H) as H1.
   destruct (gaps_G (mg+1) (Pnx P) f [G0] q s R1 ltac:(unfold Pnx;lia)
     (Forall_cons _ Gap (Forall_nil _)) ltac:(unfold Pnx in Q;lia) ltac:(cbn [length];lia) Ok H1) as (e & E & M).
   cbn [length] in M.
   do 2 eexists. exists e. eexists. split;[exact (trainM_ok _ _ _ E)|]. split;[exact M|].
   split;[unfold gapAdjG;destruct (fst f);lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,markers. reflexivity.
Qed.
