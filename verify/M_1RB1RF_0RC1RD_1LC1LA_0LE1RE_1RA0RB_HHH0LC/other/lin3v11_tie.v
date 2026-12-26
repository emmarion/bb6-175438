From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e123_tg lin3e131_foldw lin3e131_tgw lin3e136_foldv lin3e20_zone lin3e257_budget lin3e39_sz lin3e51_wakef lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e722_place lin3e723_intro lin3e723_word lin3e729_slots lin3e731_render lin3e735_band lin3e735_full lin3e93_sweep lin3f10_guard lin3f14_frozen lin3f23_bottom lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link lin3i44_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e105_skel lin3e123_tg lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e39_sz lin3e257_budget lin3e105_skel lin3e729_slots lin3f10_guard lin3f23_read lin3e722_place lin3e723_intro lin3e723_word lin3e707_cost lin3f27_link lin3f14_frozen lin3f23_bottom lin3e735_band lin3e714_step lin3e131_tgw lin3e131_foldw lin3e136_foldv lin3e731_render lin3e51_wakef lin3h97_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3i42_link lin3i03_meter lin3i44_link lin3e735_full.
Lemma word_from_E r P (g:N) q a :
 rOK r -> 128<=P -> P mod 4=0 -> priceB P g -> ChSz P -> residueB P g=3 ->
 Pnx P+36<=q -> q+2*P+8<=limit P ->
 margin r (p4 (Pnx P)) KE 1 q 1 a ->
 exists y,vitemV a (Bword P g)=Some y /\ margin r (p4 (Pnx P)) K1 0 (q+2*P+6) 3 y.
Proof.
 intros R1 L D4 Pb Ch Rb Q Lim H2. set (p:=2*P+3).
 destruct (lin3e735_band.full_cost P g L D4 Pb Rb) as (J & W & Z0). fold p in J,W,Z0.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X1.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L3.
 pose proof (limit_mono P p ltac:(unfold p;lia)) as L4.
 assert (Mono2:(p4 (2*P+4)<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (upper_room P q L ltac:(lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 destruct (frozen_one r (p4 (Pnx P)) 1 q p a g R1 X1 ltac:(unfold Pnx in Q;lia) Rm ltac:(lia)
   (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;lia) J) H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (units_from r (Pnx P) 0 (S q) 0 c p R1 I ltac:(unfold p,Pnx;lia) ltac:(unfold Pnx in Q;lia)
   ltac:(unfold p;lia) ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (small_cost p (S q+p) ltac:(unfold p;lia) ltac:(unfold p,limit in *;rewrite !Nat.pow_2_r in *;nia)) as S1.
 destruct (end_false r (p4 (Pnx P)) 0 (S q+p) d (g-lin3e51_wakef.bneed p)%N R1 X1 ltac:(unfold Pnx in Q;lia)
   ltac:(lia) Last) as (y & O & End).
 rewrite Z0 in End.
 exists y. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - replace (q+2*P+6) with (S q+p+2) by (unfold p;lia). exact End.
Qed.
Lemma bottom_word1 mg P (G g:N) q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 ->
 Pnx P+36<=q -> q+3*P+12<=limit P ->
 stateG mg P (F1,3) q s ->
 exists obj len e,StepM s obj len e /\
  stateG (mg+1) (Pnx P) (FV,3) (q+2*P+7) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L D4 ([Ga Gb] & Gr) Pb Ch Rb Q Lim H. unfold stateG in *. cbn [fst snd fK sH] in *.
 pose proof (lift_any mg (p4 P) (Pnx P) K1 0 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X1.
 pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (bank_marker (mg+1) (p4 (Pnx P)) K1 0 q 3 s G ltac:(unfold rOK in R1;lia) ltac:(lia) X1 ltac:(unfold Pnx in Q;lia)
   ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (lone_B (mg+1) P (S q) a g ltac:(unfold rOK in R1;lia) L D4 Ch ltac:(unfold Pnx in Q;lia) ltac:(lia) Pb Rb H2)
   as (y & It & End).
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists y.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ Mk') (vitemVM_ok _ _ _ It))|].
 split;[replace (q+2*P+7) with (S q+(2*P+3)+3) by lia;exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Lemma bottom_pair1 mg P y g q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> pairOK P y g ->
 Pnx P+36<=q -> q+3*P+12<=limit P ->
 stateG mg P (F1,3) q s ->
 exists obj len e,StepM s obj len e /\
  stateG (mg+1) (Pnx P) (F1,3) (q+3*P+9) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L D4 (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H. unfold stateG in *. cbn [fst snd fK sH] in *.
 assert (Mono:(0<=p4 (Pnx P))%Z) by (apply p4_nonneg).
 assert (Fr:feeRange P y) by (unfold feeRange;lia).
 destruct (lin3i44_link.bottom_feeG mg P true y q s R0 L Fr Q Lim H) as (o1 & l1 & e1 & Run1 & M1 & D1).
 cbv iota in M1. rewrite Yr in M1.
 destruct (word_from_E (mg+1) P g (q+P+3) e1 R1 L D4 Pb Ch Rb ltac:(lia) ltac:(lia) M1) as (y2 & It & End).
 do 2 eexists. exists y2.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (vitemVM_ok _ _ _ It))|].
 split;[replace (q+3*P+9) with (q+P+3+2*P+6) by lia;exact End|].
 intro T. rewrite (D1 (runsB P (Some g) T)),frozen_rear. reflexivity.
Qed.
Definition botOKG2 P (f:gfront) (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,Some g => (f=(FE,3) \/ f=(F1,3)) /\ P mod 4=0 /\ priceA P G /\ priceB P g /\ ChSz P /\ residueB P g=3
 | Some y,Some g => (f=(FE,3) \/ (f=(F1,3) /\ P mod 4=0)) /\ G=sixGap P /\ pairOK P y g
 | _,_ => botOKG P f v
 end.
Definition botG2 (f:gfront) (v:lin3e257_budget.fields) : gfront :=
 let '(_,_,a,b):=v in
 match a,b with
 | None,Some _ => (match fst f with F1=>FV | _=>F1 end,3)
 | _,_ => botG f v
 end.
Lemma botOK_2 P f v : botOKG P f v -> botOKG2 P f v.
Proof.
 destruct v as [[[n G] a] b]. unfold botOKG,botOKG2. destruct a,b;try (intro H;exact H).
 - intros (A & B). split;[left;exact A|exact B].
 - intros (A & B). split;[left;exact A|exact B].
Qed.
Lemma botG_2 P f v : botOKG P f v -> botG2 f v=botG f v.
Proof.
 destruct v as [[[n G] a] b]. unfold botOKG,botG2,botG. destruct a,b;try reflexivity.
 intros (-> & _). reflexivity.
Qed.
Theorem bottom_linkG2 mg P f v q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> botOKG2 P f v -> Pnx P+36<=q -> q+3*P+12<=limit P ->
 stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG2 f v) q' e /\ q<=q'+1 /\ q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L G Q Lim H. destruct v as [[[n G0] a] b].
 destruct a as [y|],b as [g|].
 - destruct G as ([->|(-> & D4)] & EG & W).
   + exact (lin3i44_link.bottom_linkG mg P (FE,3) (n,G0,Some y,Some g) q s R0 R1 L (conj eq_refl (conj EG W)) Q Lim H).
   + subst G0. destruct (bottom_pair1 mg P y g q s R0 R1 L D4 W Q Lim H) as (o & l & e & Run & M & D).
     exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
 - exact (lin3i44_link.bottom_linkG mg P f (n,G0,Some y,None) q s R0 R1 L G Q Lim H).
 - destruct G as ([->| ->] & D4 & Ga & Pb & Ch & Rb).
   + exact (lin3i44_link.bottom_linkG mg P (FE,3) (n,G0,None,Some g) q s R0 R1 L
       (conj eq_refl (conj D4 (conj Ga (conj Pb (conj Ch Rb))))) Q Lim H).
   + destruct (bottom_word1 mg P G0 g q s R0 R1 L D4 Ga Pb Ch Rb Q Lim H) as (o & l & e & Run & M & D).
     exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|].
     intro T. unfold slotRuns. cbn [runsA]. exact (D T).
 - exact (lin3i44_link.bottom_linkG mg P f (n,G0,None,None) q s R0 R1 L G Q Lim H).
Qed.
