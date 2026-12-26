From L3 Require lin3e318_three lin3e716_iter lin3e725_tag lin3f26_generic lin3f57_rear.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation plainRow := lin3e725_tag.plainRow.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation row_guards := lin3f26_generic.row_guards.
Local Notation shortKeep := lin3f57_rear.shortKeep.
Lemma guards_cut d r u t :
 plainRow d r -> lin3e318_three.rapid d -> pricesFit d r u (u/2) -> shortKeep d r u t -> row_guards d r u (u/2) t.
Proof.
 intros A Rp F ([i Li] & Du & Fi & Fo & Mk & Hs) a T. cbv zeta.
 destruct (Hs a T) as [H0 H2]. split;[exact H0|]. split;[exact H2|].
 split;[exact (lin3e716_iter.keep_later d r u (u/2) i (proj1 A) Li Rp Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) Fi Fo Mk a)|].
 destruct a as [|a];cbn [lin3e716_iter.savedCount].
 - rewrite Nat.add_0_r. exact F.
 - replace (u+S a) with (S (u+a)) by lia. exact (lin3e725_tag.emitted_tags d r (u+a) A).
Qed.
