(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil
 e17_to_f74_low e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e259_to_i38_budget e26_to_e485_digits e331_pack_to_pack
 e39_to_e365_tight e445_to_i49_final e448_to_f23_slots e491_to_e706_join e51_to_e93_frz e648_to_x93_return e650_to_xv4_visit e674_to_i47_put
 e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e735_band_to_full e741_to_v11_wordall e84_to_e714_step f14_to_v16_word
 f17_to_h93_rows.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i42_low.
Import lin3e41_tow lin3f27_fold.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ.
Fixpoint rowsLowG (ws:list rowD) : nat :=
 match ws with []=>0 | (d,r,u,m,v)::ws'=>(m-u)*(dP d+3)+rowsLowG ws' end.
End lin3i42_low.

Module lin3i03_word.
Import lin3b2_rle lin3e20_zone lin3e123_tg lin3e714_train lin3e39_sz lin3e105_skel lin3f10_guard lin3f23_read lin3e722_place lin3e723_intro
 lin3e723_word lin3e707_cost lin3f27_link lin3f14_frozen lin3f23_bottom lin3e735_band lin3e714_step lin3e131_tgw lin3e131_foldw lin3e136_foldv
 lin3e731_render lin3e51_wakef lin3h97_link lin3e93_sweep lin3i03_meter.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Lemma bottom_wordS mg P (G g:N) q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontS mg P FE q s ->
 exists obj len e,StepM s obj len e /\
  frontS (mg+1) (Pnx P) F1 (q+2*P+7) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L D4 ([Ga Gb] & Gr) Pb Ch Rb Q Lim H. set (p:=2*P+3).
 destruct (lin3e735_band.full_cost P g L D4 Pb Rb) as (J & W & Z0). fold p in J,W,Z0.
 pose proof (lift_any mg (p4 P) (Pnx P) KE 1 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X1.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L3.
 pose proof (limit_mono P p ltac:(unfold p;lia)) as L4.
 pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;(clear - L;lia)).
 assert (Mono2:(p4 (2*P+4)<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (bank_marker (mg+1) (p4 (Pnx P)) KE 1 q 3 s G ltac:(unfold rOK in R1;(clear - R1;lia)) ltac:(clear - Ga Gb Mono S0;lia) X1 ltac:(unfold Pnx in Q;(clear - L Q;lia))
   ltac:(discriminate) H1 ltac:(cbn [mkGc];(clear - Ga S0;lia)) ltac:(clear - Gb X1;lia)) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (upper_room P (S q) L ltac:(lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 destruct (frozen_one (mg+1) (p4 (Pnx P)) 1 (S q) p a g R1 X1 ltac:(unfold Pnx in Q;(clear - L Q;lia)) Rm ltac:(clear - Mono2 Sc p;lia)
   (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;(clear - L;lia)) J) H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (units_from (mg+1) (Pnx P) 0 (S (S q)) 0 c p R1 I ltac:(unfold p,Pnx;lia) ltac:(unfold Pnx in Q;lia)
   ltac:(unfold p;lia) ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (small_cost p (S (S q)+p) ltac:(unfold p;(clear - L;lia)) ltac:(unfold p,limit in *;rewrite !Nat.pow_2_r in *;(clear - I L L2 L4 Lim Q;nia))) as S1.
 destruct (end_false (mg+1) (p4 (Pnx P)) 0 (S (S q)+p) d (g-lin3e51_wakef.bneed p)%N R1 X1 ltac:(unfold Pnx in Q;lia)
   ltac:(lia) Last) as (y & O & End).
 rewrite Z0 in End.
 assert (It:vitemV a (Bword P g)=Some y).
 { cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O. }
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists y.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ Mk') (vitemVM_ok _ _ _ It))|].
 split;[unfold frontS;cbn [fK sH];replace (q+2*P+7) with (S (S q)+p+2) by (unfold p;lia);exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
End lin3i03_word.

Module lin3i44_link.
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e331_unit lin3e525_tick lin3e714_reserve lin3e727_six lin3e105_skel lin3e729_slots
 lin3f10_guard lin3f23_read lin3e707_cost lin3f27_link lin3e714_step lin3e93_sweep lin3e714_train lin3e718_object lin3i42_link lin3i03_meter
 lin3i03_link lin3i03_word.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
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
       ltac:(clear - R1;lia) ltac:(clear - Mono S0;lia) ltac:(clear - Y1;lia) ltac:(clear - L Q64;lia) ltac:(discriminate) E ltac:(clear - S0 Ya;lia) ltac:(clear - Yb;lia) eq_refl) as (b & O & F).
     exists b. split;[exact O|]. replace (q+P+3) with (2+(q+P+1)) by lia. exact F.
   - destruct (bank_end (mg+1) (p4 (Pnx P)) KE 1 (q+P+1) a y KV 1 (3+(q+P+1))
       ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl) as (b & O & F).
     exists b. split;[exact O|]. replace (q+P+4) with (3+(q+P+1)) by lia. exact F. }
 destruct Fin as (b & O & F).
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists b.
 split;[exact (fullM_motion _ _ _ _ O')|]. split;[exact F|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(clear - L;lia)). reflexivity.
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
End lin3i44_link.

Module lin3v11_tie.
Import lin3b2_rle lin3e20_zone lin3e123_tg lin3e525_tick lin3e714_reserve lin3e39_sz lin3e257_budget lin3e105_skel lin3e729_slots lin3f10_guard
 lin3f23_read lin3e722_place lin3e723_intro lin3e723_word lin3e707_cost lin3f27_link lin3f14_frozen lin3f23_bottom lin3e735_band lin3e714_step
 lin3e131_tgw lin3e131_foldw lin3e136_foldv lin3e731_render lin3e51_wakef lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i03_meter
 lin3i44_link lin3e735_full.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Lemma word_from_E r P (g:N) q a :
 rOK r -> 128<=P -> P mod 4=0 -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (r-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P ->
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
 destruct (frozen_one r (p4 (Pnx P)) 1 q p a g R1 X1 ltac:(unfold Pnx in Q;(clear - L Q;lia)) Rm ltac:(clear - Mono2 Sc p;lia)
   (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;(clear - L;lia)) J) H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (units_from r (Pnx P) 0 (S q) 0 c p R1 I ltac:(unfold p,Pnx;lia) ltac:(unfold Pnx in Q;lia)
   ltac:(unfold p;lia) ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (small_cost p (S q+p) ltac:(unfold p;(clear - L;lia)) ltac:(unfold p,limit in *;rewrite !Nat.pow_2_r in *;(clear - I L L2 L4 Lim Q;nia))) as S1.
 destruct (end_false r (p4 (Pnx P)) 0 (S q+p) d (g-lin3e51_wakef.bneed p)%N R1 X1 ltac:(unfold Pnx in Q;(clear - L Q p;lia))
   ltac:(clear - S1 W p;lia) Last) as (y & O & End).
 rewrite Z0 in End.
 exists y. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - replace (q+2*P+6) with (S q+p+2) by (unfold p;lia). exact End.
Qed.
Lemma bottom_word1 mg P (G g:N) q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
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
 destruct (bank_marker (mg+1) (p4 (Pnx P)) K1 0 q 3 s G ltac:(unfold rOK in R1;(clear - R1;lia)) ltac:(clear - Ga Gb S0;lia) X1 ltac:(unfold Pnx in Q;(clear - L Q;lia))
   ltac:(discriminate) H1 ltac:(cbn [mkGc];(clear - Ga S0;lia)) ltac:(clear - Gb X1;lia)) as (a & Mk & H2).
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
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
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
 destruct (word_from_E (mg+1) P g (q+P+3) e1 R1 L D4 Pb Ch Rb ltac:(clear - L Q;lia) ltac:(clear - Lim;lia) M1) as (y2 & It & End).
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
 rOK mg -> rOK (mg+1) -> 128<=P -> botOKG2 P f v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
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
End lin3v11_tie.

Module lin3v11_tierows.
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e331_unit lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots
 lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3v11_tie.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Definition rowGuardG2 mg d r u m (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m-u in let h:=u/2 in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ (0<t -> lin3h97_row.rowOK d r u) /\
 guardsW d r u h t /\ pricesFit d r m c /\
 gapsOKG f c /\ (0<t -> snd (gapsG f c)=3 /\ fst (gapsG f c)<>FV) /\
 botOKG2 P (midG f c t) v /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u m+3<=limit P.
Definition rowFrontG2 d r u m v (f:gfront) := botG2 (midG f (savedCount d r u (u/2) (m-u)) (m-u)) v.
Fixpoint rowsOKG2 mg P (f:gfront) lo hi (ws:list rowD) : Prop :=
 match ws with
 | []=>True
 | (d,r,u,m,v)::ws'=>dP d=P /\ rowGuardG2 mg d r u m v f (lo+2*length ws') hi /\
    rowsOKG2 (mg+1)%Z (Pnx P) (rowFrontG2 d r u m v f) lo (hi+rowGrow d r u m) ws'
 end.
Fixpoint rowsFrontG2 (f:gfront) (ws:list rowD) :=
 match ws with []=>f | (d,r,u,m,v)::ws'=>rowsFrontG2 (rowFrontG2 d r u m v f) ws' end.
Lemma row_restG2_lo mg d r u t v f qa s :
 let P:=dP d in
 rOK mg -> rOK (mg+1) -> 128<=P -> (0<t -> lin3h97_row.rowOK d r u) -> guardsW d r u (u/2) t ->
 (0<t -> snd f=3 /\ fst f<>FV) ->
 botOKG2 P (match t with 0=>f | S _=>(FE,3) end) v ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=qa -> qa+t*(P+3)+u/2+3*P+12<=limit P ->
 stateG mg P f qa s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG2 (match t with 0=>f | S _=>(FE,3) end) v) q' e /\
  qa<=q'+1 /\ q'<=qa+t*(P+3)+u/2+3*P+9 /\ qa+t*(P+3)<=q'+1+savedCount d r u (u/2) t /\
  forall T,den (rearAfter d r u (u/2) t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P R0 R0' L Ok Gd Nv Bg Lo Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (savedW_le d r u (u/2) t Gd) as Sv.
 destruct t as [|a].
 - cbn [rearAfter].
   destruct (bottom_linkG2 mg P f v qa s R0 R0' L Bg Lo ltac:(lia) H) as (o & l & e & q' & Run & M & W1 & W2 & D).
   exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
 - specialize (Nv ltac:(lia)). specialize (Ok ltac:(lia)). destruct f as [fr b]. cbn [fst snd] in Nv. destruct Nv as [-> Nf].
   set (fb:=match fr with F1=>true | _=>false end).
   assert (M1':funding mg fb P qa 3 s).
   { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
   destruct (rewind_c d r u Ok mg u (u/2) (S a) R1 (le_n u) Gd fb qa s ltac:(unfold Pnx in Lo;lia)
     ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
   fold P in Sz.
   destruct (bottom_linkG2 mg P (FE,3) v y e2 R0 R0' L Bg ltac:(lia) ltac:(lia) M2)
     as (o & l & e & q' & Run & M & W1 & W2 & D).
   do 3 eexists. exists q'.
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
   split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
   intro T. rewrite D2,D. reflexivity.
Qed.
Theorem row_linkG2_lo mg d r u m v f lo hi q s :
 let P:=dP d in
 rowGuardG2 mg d r u m v f lo hi -> lo<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (rowFrontG2 d r u m v f) q' e /\
  q<=q'+2 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u m v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. unfold rowGuardG2,rowGrow,rowFrontG2,rowRuns,afterPasses,midG in *. cbv zeta in G. fold P in G|-*.
 remember (m-u) as t eqn:Et.
 remember (savedCount d r u (u/2) t) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Lo64:64<=q) by (unfold Pnx in Lo;lia).
 pose proof (savedW_le d r u (u/2) t Gd) as Sv. rewrite <-Ec in Sv.
 destruct (gaps_G mg P f _ q s R0 L Tg Lo64 ltac:(rewrite Len;lia) ltac:(rewrite Len;exact Gk) H) as (e1 & E1 & M1).
 rewrite Len in M1.
 assert (Adj:gapAdjG f c<=1 /\ gapAdjG f c<=c) by (unfold gapAdjG;destruct c,(fst f);lia).
 pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Bg':botOKG2 P (match t with 0=>gapsG f c | S _=>(FE,3) end) v) by (destruct t;exact Bg).
 destruct (row_restG2_lo mg d r u t v (gapsG f c) (q+c-gapAdjG f c) e1 R0 R0' L Ok Gd Nv Bg'
   ltac:(fold P;(clear - Adj Lo Lo64 P Q;lia)) ltac:(fold P;(clear - Ec Hi Lo64 P Q;lia)) M1) as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|].
 split;[destruct t;exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite trailRuns_den,markers,D. reflexivity.
Qed.
Theorem rows_linkG2_lo ws : forall mg P f lo hi q s,
 rowsOKG2 mg P f lo hi ws -> lo+2*length ws<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+Z.of_nat (length ws)) (liftP (length ws) P) (rowsFrontG2 f ws) q' e /\
  q<=q'+2*length ws /\ q'<=q+rowsGrow ws /\ q+rowsLowG ws<=q'+2*length ws /\
  forall T,den (rowsRuns ws T) 0inf=obj (den T 0inf).
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P f lo hi q s G Q H.
 - exists (fun x:side=>x),0,s,q. cbn [length liftP rowsFrontG2 rowsGrow rowsRuns rowsLowG].
   split;[exact (trainM_ok _ _ _ (eq_refl:vtrain s []=Some s))|].
   split;[replace (mg+Z.of_nat 0)%Z with mg by lia;exact H|]. split;[lia|]. split;[lia|]. split;[lia|]. intro T. reflexivity.
 - cbn [rowsOKG2] in G. destruct G as (EP & G & Rest). subst P. cbn [length] in Q.
   destruct (row_linkG2_lo mg d r u m v f _ hi q s G ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   destruct (IH _ _ _ _ _ q1 e1 Rest ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length liftP rowsFrontG2 rowsGrow rowsRuns rowsLowG].
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
   split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
   split;[lia|]. split;[lia|]. split;[(clear - V1 V2 W1;lia)|].
   intro T. rewrite D1,D2. reflexivity.
Qed.
Lemma mid_bot P f c t v : botOKG P (midG f c t) v -> botOKG2 P (midG f c t) v /\ botG2 (midG f c t) v=botG (midG f c t) v.
Proof. intro H. split;[exact (botOK_2 _ _ _ H)|exact (botG_2 _ _ _ H)]. Qed.
Lemma guard_2 mg d r u m v f lo hi :
 rowGuardG mg d r u m v f lo hi -> rowGuardG2 mg d r u m v f lo hi /\ rowFrontG2 d r u m v f=rowFrontG d r u m v f.
Proof.
 unfold rowGuardG,rowGuardG2,rowFrontG2,rowFrontG. cbv zeta. intros (A & B & C & D & E & F & G & H & I & J).
 destruct (mid_bot _ _ _ _ _ I) as [I2 E2]. split;[|exact E2].
 repeat (split;[assumption|]). exact J.
Qed.
Lemma slot_F1 P n G a g :
 botOKG P (FE,3) (n,G,a,Some g) -> P mod 4=0 ->
 botOKG2 P (F1,3) (n,G,a,Some g) /\ botG2 (F1,3) (n,G,a,Some g)=(match a with None=>FV | Some _=>F1 end,3).
Proof.
 unfold botOKG,botOKG2,botG2,botG. destruct a as [y|].
 - intros (_ & B) D4. split;[|reflexivity]. split;[right;split;[reflexivity|exact D4]|exact B].
 - intros (_ & B) _. split;[|reflexivity]. split;[right;reflexivity|exact B].
Qed.
Lemma guard_tie2 mg d r u v f lo hi :
 rOK mg -> rOK (mg+1) -> 128<=dP d -> pricesFit d r u (u/2) ->
 gapsOKG f (u/2) -> botOKG2 (dP d) (gapsG f (u/2)) v ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+(u+3*dP d+10)+3<=limit (dP d) ->
 rowGuardG2 mg d r u u v f lo hi.
Proof.
 intros R0 R1 L Pf Gk Bg Lo Hi. unfold rowGuardG2,rowGrow. cbv zeta. rewrite Nat.sub_diag.
 change (savedCount d r u (u/2) 0) with (u/2).
 split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[intro A;exfalso;lia|].
 split;[intros a A;exfalso;lia|]. split;[exact Pf|]. split;[exact Gk|]. split;[intro A;exfalso;lia|].
 split;[exact Bg|]. split;[exact Lo|].
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
End lin3v11_tierows.

Module lin3v13_slot.
Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e111_int lin3e111_marg lin3e331_unit lin3e525_tick
 lin3e707_train lin3e714_reserve lin3e39_sz lin3e105_skel lin3e729_slots lin3f10_guard lin3f23_read lin3e722_place lin3e723_intro lin3e723_train
 lin3e734_frozen lin3e707_cost lin3f27_link lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3h97_link lin3e93_sweep lin3e714_train
 lin3e718_object lin3i42_link lin3i03_meter lin3e727_six lin3v11_tie.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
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
End lin3v13_slot.
