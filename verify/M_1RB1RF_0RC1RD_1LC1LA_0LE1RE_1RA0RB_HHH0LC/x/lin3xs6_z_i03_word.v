(* lin3xs6_z_i03_word: lin3i03_word WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i03_word. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e123_tg lin3e131_foldw lin3e131_tgw lin3e136_foldv lin3e20_zone lin3e39_sz lin3e51_wakef lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e722_place lin3e723_intro lin3e723_word lin3e731_render lin3e735_band lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3f23_bottom lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e105_skel lin3e123_tg lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e39_sz lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e722_place lin3e723_intro lin3e723_word lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f14_frozen lin3xs6_z_f14_frozen lin3f23_bottom lin3e735_band lin3e714_step lin3xs6_z_e714_step lin3e131_tgw lin3e131_foldw lin3e136_foldv lin3e731_render lin3e51_wakef lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3i03_meter.
From L3 Require Import lin3i03_word.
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
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 assert (Mono2:(p4 (2*P+4)<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (bank_marker (mg+1) (p4 (Pnx P)) KE 1 q 3 s G ltac:(unfold rOK in R1;lia) ltac:(lia) X1 ltac:(unfold Pnx in Q;lia)
   ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (upper_room P (S q) L ltac:(lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 destruct (frozen_one (mg+1) (p4 (Pnx P)) 1 (S q) p a g R1 X1 ltac:(unfold Pnx in Q;lia) Rm ltac:(lia)
   (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;lia) J) H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (units_from (mg+1) (Pnx P) 0 (S (S q)) 0 c p R1 I ltac:(unfold p,Pnx;lia) ltac:(unfold Pnx in Q;lia)
   ltac:(unfold p;lia) ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (small_cost p (S (S q)+p) ltac:(unfold p;lia) ltac:(unfold p,limit in *;rewrite !Nat.pow_2_r in *;nia)) as S1.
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
