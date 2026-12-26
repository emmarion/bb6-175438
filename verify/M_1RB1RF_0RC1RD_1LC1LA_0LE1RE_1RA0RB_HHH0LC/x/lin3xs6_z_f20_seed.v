(* lin3xs6_z_f20_seed: lin3f20_seed WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f20_seed. *)
From L3 Require lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e38_lvl lin3e38_sz lin3e41_tow lin3e504_hist lin3e51_sweepv lin3e573_order lin3e653_find lin3e664_prefix lin3e669_align lin3e669_origin lin3e671_law lin3e695_law lin3e696_last lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e717_cap lin3e717_digits lin3e717_gap lin3e717_paid lin3e93_sweep lin3e9_unit lin3f17_row lin3xs6_z_f17_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_sz lin3e38_lvl lin3e41_tow lin3e51_sweepv lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e664_prefix lin3e669_origin lin3e671_law lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e259_index lin3e695_law lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e717_cap lin3e717_gap lin3e717_paid lin3e715_saved lin3e696_last lin3e669_align lin3e653_find lin3e695_law lin3e671_law lin3e717_digits lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3f20_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Lemma unit_alone mg P f s a gs g y :
 (1<=mg)%Z -> 128<=P -> 64<=y -> y<=limit P -> endBounds P y g ->
 vtrain s gs=Some a -> rowAt mg P f y 2 a ->
 exists u,vobj s (OA gs g)=Some u /\
  margin mg (p4 P) (if f then KE else KV) 0 (3+y) 3 u.
Proof.
 intros R L Q U0 ([A B] & Rs) E H. unfold rowAt in *.
 destruct f;cbn [rowK rowH] in *.
 - destruct (bank_end mg (p4 P) K1 1 y a g KE 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite E. exact (conj F V).
 - destruct (bank_end mg (p4 P) KE 0 y a g KV 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite E. exact (conj F V).
Qed.
