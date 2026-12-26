(* lin3xs6_z_f17_row: lin3f17_row WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f17_row. *)
From L3 Require lin3e105_skel lin3e111_marg lin3e51_sweepv lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e717_paid lin3e93_sweep lin3f16_older lin3xs6_z_f16_older.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f17_row.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Definition rowAt mg P f q b := margin mg (p4 P) (rowK f) (rowH f) q b.
Lemma rejoin_h r P h q s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P ->
 margin r (p4 P) KV h q 3 s -> taggedGap P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) KE h q 3 d.
Proof.
 intros R L (Q & U) F ((A & B) & T).
 pose proof (big_price P L) as Y. pose proof (small_cost P q L U) as D.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=3) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X & V & W).
 exists d. split;[exact X|]. split.
 - eapply vmk_sk;[exact X|exact F|]. rewrite T. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*p4 P))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*p4 P))%Z.
   lin3xs6_rel.resc.
Qed.
Lemma row_unit mg P f s a gs g hs y :
 (1<=mg)%Z -> 128<=P -> 64<=y -> y+3+length hs<=limit P -> 0<length hs ->
 Forall (taggedGap P) hs -> endBounds P y g ->
 vtrain s gs=Some a -> rowAt mg P f y 2 a ->
 exists u d,vobj s (OA gs g)=Some u /\ vtrain u hs=Some d /\
  rowAt mg P false (y+3+length hs-(if f then 0 else 1)) 3 d.
Proof.
 intros R L Q U N T ([A B] & Rs) E H. unfold rowAt in *.
 assert (U0:y<=limit P) by lia.
 destruct f;cbn [rowK rowH] in *.
 - destruct (bank_end mg (p4 P) K1 1 y a g KE 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V.
   destruct (tagged_train mg P KE 0 hs R L ltac:(discriminate) T (3+y) u ltac:(lia) ltac:(lia) V)
     as (d & X & W).
   exists u,d. cbn [vobj]. rewrite E. split;[exact F|]. split;[exact X|].
   replace (y+3+length hs-0) with (3+y+length hs) by lia. exact W.
 - destruct (bank_end mg (p4 P) KE 0 y a g KV 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V.
   destruct T as [|g0 hs G0 T];cbn [length] in *;[lia|].
   destruct (rejoin_h mg P 0 (3+y) u g0 R L ltac:(lia) V G0) as (v & X0 & V0).
   destruct (tagged_train mg P KE 0 hs R L ltac:(discriminate) T (3+y) v ltac:(lia) ltac:(lia) V0)
     as (d & X & W).
   exists u,d. cbn [vobj vtrain]. rewrite E,X0. split;[exact F|]. split;[exact X|].
   replace (y+3+S (length hs)-1) with (3+y+length hs) by lia. exact W.
Qed.
