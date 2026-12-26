(* lin3xs6_z_f75_vend: lin3f75_vend WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f75_vend. *)
From L3 Require lin3e105_skel lin3e111_marg lin3e126_foldz lin3e714_reserve lin3xs6_z_e714_reserve lin3e82_word lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f43_vend lin3xs6_z_f43_vend.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve.
Import ListNotations.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e126_foldz lin3e111_marg lin3e105_skel lin3e93_sweep.
From L3 Require Import lin3e126_foldz lin3e111_marg lin3e82_word lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep lin3f43_vend lin3xs6_z_f43_vend.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f75_vend.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma vend_e2 r X h q b s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q b s ->
 exists a h' q',vendV s g=Some a /\ margin r X KE h' q' (rN g) a /\ q+1<=q'<=q+2.
Proof.
 intros R0 A Q [L U] F. pose proof R0 as [R1 _].
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & Len & -> & _).
 pose proof (mde_bound q) as MB. assert (ME:(0<=mdeZ (Z.of_nat q))%Z) by (unfold mdeZ;nia). pose proof (bres_lt I) as BL. assert (PP:(0<p4 q)%Z) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (RN:rN g<4) by (unfold rN;pose proof (N.mod_lt g 4 ltac:(lia));lia).
 assert (NN:(0<=r*(224*X-Z.of_N g-16))%Z) by (apply Z.mul_nonneg_nonneg;lia).
 unfold keep in D. cbn [isV zl] in D.
 destruct Hd as [|hd [|i l]];cbn [Mg] in M.
 - cbn [vendV]. unfold lval. cbn [hv].
   destruct M as [M|M].
   + iftrue. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
   + iftrue. iffalse. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
 - destruct M as [Hh M].
   assert (Cases:hd=0 \/ hd=1) by lia. clear Hh.
   destruct Cases as [-> | ->];cbn [Z.of_nat Pos.of_succ_nat] in M;
   cbn [vendV];unfold lval;cbn [hv];rewrite p4S';cbn [Z.of_nat Pos.of_succ_nat];
   (iftrue;exists ((KE,[],2+q,(-8*I-16+32*p4 q-Z.of_N g)%Z):sst),0,(2+q);split;[reflexivity|];split;[|lia];
    split;
    [cbn [fits length];repeat split;unfold bokP;left;split;[exact RN|];apply bres_end;
     exists (-2*I-4+8*p4 q)%Z;lia
    |exists (8*m-Z.of_N g-16)%Z;cbn [Mg zl];change (2+q) with (S (S q));rewrite !p4S';
     unfold keep;cbn [isV];split;[|lin3xs6_rel.resc]]).
   + left. lia.
   + right. lia.
 - destruct M.
Qed.
