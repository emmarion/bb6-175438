(* lin3ya8_z_exi_bottom: lin3exi_bottom over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3k_phi lin3b1_jump lin3xe3_num lin3xs6_z_xe3_bottom.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3exi_bottom.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation Lp := lin3k_phi.Lp.
Local Notation overrun := lin3xe3_num.overrun.
Lemma marks r X h V gs : (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<=length gs -> (BQ (q+j)<=V)%Z) -> margin r X KE h q b s ->
 exists d,vtrain s gs=Some d /\ margin r X KE h (q+length gs) (endRes b gs) d.
Proof.
 intros R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
   destruct (lin3xs6_z_xe3_bottom.mark_any r X h q b s g R M ltac:(lia) Y Q ltac:(lia) ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia)) as (e & E1 & D1).
   + intros j J. replace (S q+j) with (q+S j) by lia. apply Co. cbn [length]. lia.
   + exact D.
   + exists e. cbn [vtrain length endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
