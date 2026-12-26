From L3 Require lin3e105_skel lin3e20_zone lin3e257_forget lin3e257_measured lin3e259_index lin3e504_hist lin3e549_second lin3e551_gap lin3e668_law lin3e714_train lin3e715_saved lin3e720_land lin3e724_tok lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e105_skel lin3e257_measured lin3e504_hist lin3e714_train lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e720_land lin3e724_tok lin3e551_gap lin3e668_law lin3e257_forget lin3e504_hist lin3e549_second lin3e259_index.
Local Open Scope nat_scope.
Lemma rich_tagged P v : richToken P v -> lin3e715_saved.taggedGap (Pnx P) (Z.to_N v).
Proof.
 intros ((A & B) & M). pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0.
 assert (V:(0<=v)%Z) by lia.
 split.
 - unfold lin3e714_train.ranged. rewrite Z2N.id by exact V. lia.
 - assert (E:(Z.to_N v mod 4=3)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. rewrite Z2N.id by exact V. exact M. }
   unfold lin3e105_skel.rN. rewrite E. reflexivity.
Qed.
Lemma slots_zero k C : 12<=C -> C mod 4=0 ->
 let u:=S (finalCall C) in let v:=launch u in
 slots k C=(markerAt 2 v,Z.to_N (normalGap k u),None,None).
Proof.
 intros L M u v. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v.
 change (atR (lowD k 3) 0 (lin3e504_hist.due k v,(markerAt 2 v,Z.to_N (normalGap k u),None,None)))
  with (lin3e504_hist.due k v,(markerAt 2 v,Z.to_N (normalGap k u),@None N,@None N)).
 reflexivity.
Qed.
