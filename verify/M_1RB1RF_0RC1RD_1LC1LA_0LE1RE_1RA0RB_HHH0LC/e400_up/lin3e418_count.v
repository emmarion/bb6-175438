From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e283_scheme lin3e388_link lin3e389_date lin3e374_dates lin3e257_forget lin3e257_measured lin3e411_clock lin3e412_range.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma third_age m :
 age (over highMode) (age highMode (start3 m))=4*m.
Proof.
 unfold age,start3. change (lost highMode) with 0. change (lost (over highMode)) with 3.
 replace ((48+64*m)/4-0) with (12+16*m)
   by (replace (64*m) with (16*m*4) by lia;rewrite Nat.div_add by lia;change (48/4) with 12;lia).
 replace (16*m) with (4*m*4) by lia. rewrite Nat.div_add by lia. change (12/4) with 3. lia.
Qed.
Lemma third_markers d f g m ss top :
 scheduled [d;f;g] ss highMode (start3 m) top -> markers top=2*m.
Proof.
 intro H. destruct ss as [|s [|t [|u tail]]];cbn [scheduled] in H;try tauto.
 destruct H as (_ & _ & (_ & _ & Count) & _ & <-).
 rewrite third_age in Count. rewrite Count.
 change (0-2+(4*m+1)/2=2*m).
 replace (4*m+1) with (1+2*m*2) by lia. rewrite Nat.div_add by lia. reflexivity.
Qed.
Lemma counted_start m n irr l R i y c :
 let ka:=level n in let ds:=threeD ka 3 in
 DatedBoth n irr l R ds 8 highMode (start3 m) (cleared i y) c -> i=2*m.
Proof.
 intros ka ds X.
 exact (third_markers (lowD ka 3) (middle ka 3) (highD ka) m _ _ (proj1 X)).
Qed.
