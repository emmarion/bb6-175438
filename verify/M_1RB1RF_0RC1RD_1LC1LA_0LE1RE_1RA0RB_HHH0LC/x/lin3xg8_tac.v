(* lin3xg8_tac: tactics of the copies written by work/lin3xg8/genfast.py: `eqs rw` closes (copy = original) by rewriting, also under the binders of the list tests *)
From L3 Require lin3w48_fast lin3y01g_cap lin3y01h_cap.
From Coq Require Import List Bool.
Lemma allE_ext f g l : (forall i,f i=g i) -> lin3w48_fast.allE f l=lin3w48_fast.allE g l. Proof. intro H. induction l as [|x l IH];[reflexivity|]. cbn [lin3w48_fast.allE]. rewrite H,IH. reflexivity. Qed.
Lemma allG_ext {A} (f g:A->bool) l : (forall i,f i=g i) -> lin3y01g_cap.allZ f l=lin3y01g_cap.allZ g l. Proof. intro H. induction l as [|x l IH];[reflexivity|]. cbn [lin3y01g_cap.allZ]. rewrite H,IH. reflexivity. Qed.
Lemma allH_ext {A} (f g:A->bool) l : (forall i,f i=g i) -> lin3y01h_cap.allZ f l=lin3y01h_cap.allZ g l. Proof. intro H. induction l as [|x l IH];[reflexivity|]. cbn [lin3y01h_cap.allZ]. rewrite H,IH. reflexivity. Qed.
Lemma forallb_ext {A} (f g:A->bool) l : (forall i,f i=g i) -> forallb f l=forallb g l. Proof. intro H. induction l as [|x l IH];[reflexivity|]. cbn [forallb]. rewrite H,IH. reflexivity. Qed.
Lemma if_ext (a b c a' b' c':bool) : a=a' -> b=b' -> c=c' -> (if a then b else c)=(if a' then b' else c'). Proof. intros -> -> ->. reflexivity. Qed.
Ltac eqs rw := rw;repeat (first [reflexivity | apply if_ext | apply allE_ext;intro | apply allG_ext;intro | apply allH_ext;intro | apply forallb_ext;intro | match goal with |- match ?x with Some _ => _ | None => _ end=_ => destruct x end];rw);try reflexivity.
