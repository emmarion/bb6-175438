From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e331_unit lin3e108_l1s lin3e332_fast lin3e331_read lin3e331_pack lin3e332_schedule.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma postpend ka ms : forall i t G os more,
 trlO ka i t G (os++more) ms = trlO ka i t G os ms ++ more.
Proof.
 induction ms as [|[m [k|]] ms IH]; intros; cbn [trlO]; [reflexivity| |];
 rewrite <- IH; reflexivity.
Qed.
Lemma pack_last ka os : forall pre ks pending g gs,
 pack ka pre os = Some (ks,pending) ->
 pack ka pre (os++[OFull (g,gs)]) = Some (ks++[packA pending (PK ka) g],gs).
Proof.
 induction os as [|[[x xs]|[|k] j t x xs] os IH]; intros pre ks pending g gs H;
 cbn [pack] in H; try discriminate.
 - injection H as <- <-. reflexivity.
 - destruct (pack ka xs os) as [[ys z]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [app pack]. rewrite (IH _ _ _ g gs E). reflexivity.
 - destruct (pack ka xs os) as [[ys z]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [app pack]. rewrite (IH _ _ _ g gs E). reflexivity.
Qed.
Lemma lead_eq ka nn t g :
 lead ka nn t g = map (send ka (i0K ka+(nn-2))) (seq 3 (t-1))++[g].
Proof. unfold lead,send. f_equal. apply map_ext. intro j. now rewrite quick_eq. Qed.
Lemma reset_G ka G ms : ms<>[] -> trlG ka G ms = L6K ka.
Proof.
 assert (A:forall l, trlG ka (L6K ka) l=L6K ka) by (induction l;auto).
 destruct ms; [contradiction|]. intros _. apply A.
Qed.
