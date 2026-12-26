(* lin3xs6_z_v23_word: lin3v23_word WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v23_word. *)
From BusyCoq Require Individual62.
From L3 Require lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e131_foldw lin3e131_tgw lin3e136_foldv lin3e17_val lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e51_wakef lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e722_place lin3e723_intro lin3e723_word lin3e731_render lin3e735_band lin3e735_full lin3xs6_z_e735_full lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3f17_item lin3xs6_z_f17_item lin3f23_bottom lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f79_base lin3h97_link lin3xs6_z_h97_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e93_sweep.
From L3 Require Import lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3e39_sz lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e722_place lin3e723_intro lin3e723_word lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f14_frozen lin3xs6_z_f14_frozen lin3f23_bottom lin3e735_band lin3e714_step lin3xs6_z_e714_step lin3e131_tgw lin3e131_foldw lin3e136_foldv lin3e731_render lin3e51_wakef lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e735_full lin3xs6_z_e735_full lin3b1_jump lin3e123_tg lin3e131_tgw lin3e131_foldw lin3e105_skel lin3e735_band.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v23_word.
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
Local Open Scope nat_scope.
Lemma wake_any r X h q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N (6*LpN p)<=X)%Z ->
 bchk p g=true -> margin r X K1 h q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & E & -> & H).
 assert (Y:bres I=1) by (unfold bokP in H;lia).
 destruct (frz1F_mg Hd q I p m ltac:(lia) M B L Y) as (a & J & T & V).
 exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb].
 split;[exact J|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - pose proof (frz1F_sk _ _ _ _ _ J Y) as Fits. rewrite E in Fits. exact Fits.
 - eexists. split;[exact T|]. unfold keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma train_one r P h p q s :
 (1<=r)%Z -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) K1 h q 0 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) K1 h (q+p) 2 d.
Proof.
 intros R L J Q U F. destruct p as [|p];[lia|].
 destruct (bank_marker r (p4 P) K1 h q 0 s (6*LpF p)%N R
   (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q
   ltac:(discriminate) F (N2Z.is_nonneg _) (proj2 (six_bound _ _ ltac:(exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (proj2 J))))))
   as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P K1 h p R L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Lemma close_any r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV h (q+3) (rN g) a.
Proof.
 intros R A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & H).
 assert (K:kend (K1,h,q,2) false (rN g)=Some (KV,h,3+q,rN g)) by reflexivity.
 destruct (vend_mg K1 Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K H)) as (a & E & J & T).
 exists a. split;[exact E|]. split.
 - replace (q+3) with (3+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact J|]. unfold keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Theorem lone_head r P q s g :
 let p:=2*P+3 in
 (1<=r)%Z -> 128<=P -> P mod 4=0 -> ChSz P -> 64<=q -> S q<=limit P ->
 priceB P g -> residueB P g=3 -> margin r (p4 (Pnx P)) K1 1 q 1 s ->
 exists a,vitemV s (Bword P g)=Some a /\ margin r (p4 (Pnx P)) KV 0 (q+p+4) 3 a.
Proof.
 intros p R L D Word Q U B T H.
 destruct (long_price _ _ L U) as ([A C] & E).
 destruct (long_price P q L ltac:(lia)) as ([A0 C0] & E0).
 destruct (spare_cost _ L) as [[Y F] G].
 destruct (full_cost _ _ L D B T) as (J & W & Z0). fold p in A,C,E,A0,C0,E0,Y,F,G,J,W,Z0.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X.
 destruct (wake_any r (p4 (Pnx P)) 1 q p s g R X Q ltac:(lia) ltac:(lia)
   (bchk_fz _ _ (child_length _ Word) ltac:(lia) J) H) as (a & Eq & Pw & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (train_one r _ 0 p (S q) a R I ltac:(unfold Pnx,p;lia) ltac:(lia) E Next) as (d & V & Last).
 destruct (close_any r _ 0 (S q+p) d (g-bneed p)%N R X ltac:(lia) ltac:(lia) ltac:(lia) Last)
    as (y & O & End).
 rewrite Z0 in End. exists y. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw,Bw,V. exact O.
 - replace (q+p+4) with (S q+p+3) by lia. exact End.
Qed.
Theorem word_alone1 mg P (G g:N) q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 lin3xs6_z_f27_link.frontAt mg P lin3f27_link.F1 q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) lin3f27_link.FV (q+2*P+8) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L D4 ([Ga Gb] & Gr) Pb Ch Rb Q Lim H. unfold lin3xs6_z_f27_link.frontAt in *.
 cbn [lin3f27_link.fK lin3f27_link.fH] in *.
 pose proof (lift_any mg (p4 P) (Pnx P) K1 1 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X1.
 pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (bank_marker (mg+1) (p4 (Pnx P)) K1 1 q 3 s G ltac:(unfold rOK in R1;lia) ltac:(lia) X1 ltac:(unfold Pnx in Q;lia)
   ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (lone_head (mg+1) P (S q) a g ltac:(unfold rOK in R1;lia) L D4 Ch ltac:(unfold Pnx in Q;lia)
   ltac:(unfold limit in *;rewrite Nat.pow_2_r in *;nia) Pb Rb H2)
   as (y & It & End).
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists y.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[replace (q+2*P+8) with (S q+(2*P+3)+4) by lia;exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Lemma word_from_E0 r P (g:N) q a :
 rOK r -> 128<=P -> P mod 4=0 -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (r-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P ->
 margin r (p4 (Pnx P)) KE 0 q 1 a ->
 exists y,vitemV a (Bword P g)=Some y /\ margin r (p4 (Pnx P)) K1 1 (q+2*P+5) 3 y.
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
 destruct (frozen_one r (p4 (Pnx P)) 0 q p a g R1 X1 ltac:(unfold Pnx in Q;lia) Rm ltac:(lia)
   (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;lia) J) H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (units_from r (Pnx P) 1 q 0 c p R1 I ltac:(unfold p,Pnx;lia) ltac:(unfold Pnx in Q;lia)
   ltac:(unfold p;lia) ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (small_cost p (q+p) ltac:(unfold p;lia) ltac:(unfold p,limit in *;rewrite !Nat.pow_2_r in *;nia)) as S1.
 destruct (end_false r (p4 (Pnx P)) 1 (q+p) d (g-lin3e51_wakef.bneed p)%N R1 X1 ltac:(unfold Pnx in Q;lia)
   ltac:(lia) Last) as (y & O & End).
 rewrite Z0 in End.
 exists y. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - replace (q+2*P+5) with (q+p+2) by (unfold p;lia). exact End.
Qed.
Theorem pair_one1 mg P y g q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> lin3h97_link.pairOK P y g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 lin3xs6_z_f27_link.frontAt mg P lin3f27_link.F1 q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) lin3f27_link.F1 (q+3*P+9) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1' L D4 (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 unfold lin3xs6_z_f27_link.frontAt in H. cbn [lin3f27_link.fK lin3f27_link.fH] in H.
 destruct (lin3xs6_z_f17_item.paid_train mg K1 1 R1 ltac:(discriminate) P q s L Q64 ltac:(lia) H) as (a & Tr & Va).
 unfold lin3xs6_z_f17_item.creditG in Va.
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 destruct (bank_end (mg+1) (p4 (Pnx P)) K1 1 (q+P+1) a y KE 0 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (b & O & F).
 rewrite Yr in F. replace (3+(q+P+1)) with (q+P+4) in F by lia.
 destruct (word_from_E0 (mg+1) P g (q+P+4) b R1' L D4 Pb Ch Rb ltac:(lia) ltac:(lia) F) as (e & X & K).
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O') (lin3f79_base.vitemVC_okL _ _ _ X))|].
 split;[unfold lin3xs6_z_f27_link.frontAt;cbn [lin3f27_link.fK lin3f27_link.fH];replace (q+3*P+9) with (q+P+4+2*P+5) by lia;exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear. reflexivity.
Qed.
