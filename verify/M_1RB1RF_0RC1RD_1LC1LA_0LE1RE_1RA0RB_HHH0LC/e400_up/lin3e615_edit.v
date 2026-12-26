From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e281_clear lin3e582_path.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition settleGap (v:nat) (w:lev) : lev :=
 let '(gs,_,_) := w in (removelast gs++[N.of_nat v],None,None).
Fixpoint paidRows (v:nat) (z:list lev) : list lev :=
 match z with
 | [] => []
 | [w] => [settleGap v w]
 | w::t => w::paidRows v t
 end.
Lemma paid_cons v w t :
 t<>[] -> paidRows v (w::t)=w::paidRows v t.
Proof. destruct t;[contradiction|reflexivity]. Qed.
Lemma paid_leaf v P rs G a b :
 paidRows v [lvOf P (rs,G,a,b)]=[lvOf P (rs,N.of_nat v,None,None)].
Proof.
 cbn [paidRows settleGap lvOf]. rewrite removelast_last. reflexivity.
Qed.
Theorem change_token d ds row ss r v u :
 shortPath d ds row ss r ->
 let rows a:=zoneT (d::ds) (cleared (d::ds) (row::ss) r a) [] in
 paidRows v (rows u)=rows (N.of_nat (v+2)).
Proof.
 revert d row ss r. induction ds as [|f ds IH];intros d row ss r T;
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction;
 destruct ss as [|s ss];try solve [exact (False_rect _ (proj2 T))].
 - cbn [cleared zoneT]. unfold empty_row. rewrite paid_leaf.
   replace (N.of_nat (v+2)-2)%N with (N.of_nat v) by lia. reflexivity.
 - cbn [cleared zoneT]. rewrite paid_cons by discriminate. f_equal.
   exact (IH f s ss _ (proj2 (proj2 T))).
Qed.
