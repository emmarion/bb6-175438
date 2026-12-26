(* lin3xs6_z_f31_pair: lin3f31_pair WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f31_pair. *)
From L3 Require lin3b1_jump lin3e105_skel lin3e111_marg lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e51_sweepv lin3e51_wakef lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3f17_item lin3xs6_z_f17_item lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3e731_render lin3e136_foldv lin3e131_foldw lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3f14_frozen lin3xs6_z_f14_frozen lin3f17_item lin3xs6_z_f17_item lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f31_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma bottom_unit1 mg P fr y q s :
 rOK mg -> 128<=P -> fr<>FV -> feeOK1 P y -> Z.to_nat (mg-536870912)+(P+40)<=q -> q+P+4<=limit P ->
 frontAt mg P fr q s ->
 exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
  margin (mg+1) (p4 (2*P+6)) (match fr with FE=>KV | _=>KE end) 0 (q+P+4) 1 e.
Proof.
 intros R0 L J (Fl & Fu & Fr) Q Lim H. unfold frontAt in *.
 assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Jk:fK fr<>KV) by (destruct fr;try discriminate;congruence).
 destruct (lin3xs6_z_f17_item.paid_train mg (fK fr) (fH fr) R Jk P q s L ltac:(lia) ltac:(lia) H) as (a & Tr & Va).
 unfold lin3xs6_z_f17_item.creditG in Va.
 pose proof (lift_any mg (p4 P) (2*P+6) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as V1.
 pose proof (lin3e707_cost.small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 pose proof (p4_le P (2*P+6) ltac:(lia)) as Mn.
 pose proof (big_price (2*P+6) ltac:(lia)) as Bp.
 pose proof (Fl (q+P+1) ltac:(lia)) as A.
 replace (q+P+4) with (3+(q+P+1)) by lia.
 destruct fr;cbn [fK fH] in *;[| |congruence].
 - destruct (lin3xs6_z_e714_step.bank_end (mg+1) (p4 (2*P+6)) KE 0 (q+P+1) a y KV 0 (3+(q+P+1)) ltac:(lia)
     ltac:(lia) Bp ltac:(lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
   rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
 - destruct (lin3xs6_z_e714_step.bank_end (mg+1) (p4 (2*P+6)) K1 1 (q+P+1) a y KE 0 (3+(q+P+1)) ltac:(lia)
     ltac:(lia) Bp ltac:(lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
   rewrite Fr in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
Qed.
Lemma word_one r P q s g :
 let p:=2*P+3 in
 rOK r -> rOK (r+1) -> 128<=P -> Z.to_nat (r-536870912)+(Pnx P+35)<=q+p -> q+p<=limit (2*P+1) -> 64<=q ->
 bchk p g=true -> (BQ (q+p)<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z ->
 margin r (p4 (2*P+6)) KE 0 q 1 s ->
 exists b,vitemV s (Bword P g)=Some b /\
  margin (r+1) (p4 (Pnx P)) K1 1 (q+p+2) (rN (g-bneed p)) b.
Proof.
 intros p R0 R1 L Q U Q64 Chk Gp H.
 destruct (upper_room P q L ltac:(unfold p in U;lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 pose proof (p4_le (2*P+4) (2*P+6) ltac:(lia)) as Mn.
 pose proof (big_price (2*P+6) ltac:(lia)) as X1.
 assert (Sc2:(Z.of_N (6*lin3b1_jump.LpN p)+40<=32*p4 (2*P+6))%Z) by lia.
 destruct (frozen_one r (p4 (2*P+6)) 0 q p s g R0 X1 Q64 Rm Sc2 Chk H) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 assert (Lm:limit (2*P+1)<=limit (2*P+6)) by (apply limit_mono;lia).
 destruct (units_from r (2*P+6) 1 q 0 c p R0 ltac:(lia) ltac:(unfold p;lia) Q64 ltac:(lia)
   ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (lift_any r (p4 (2*P+6)) (Pnx P) KE 1 (q+p) 2 d R0 (p4_nonneg _) ltac:(lia) Last) as Last2.
 destruct (end_false (r+1)%Z (p4 (Pnx P)) 1 (q+p) d (g-bneed p)%N R1 (big_price (Pnx P) ltac:(unfold Pnx;lia))
   ltac:(lia) Gp Last2) as (y & O & End).
 exists y. split;[|exact End].
 cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
