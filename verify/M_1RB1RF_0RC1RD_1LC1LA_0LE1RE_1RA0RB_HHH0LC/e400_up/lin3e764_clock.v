From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e626_clock.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e584_row lin3e584_plan lin3e635_stream lin3e634_seed lin3e636_ports lin3e636_base lin3e565_tail lin3e653_find.
Import ListNotations.
From L3 Require Import lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lag z i := if i <? 5+z then 0 else 512*4^z.
Definition stampZ z i u := 4^i*(u+4)-lag z i-5.
Definition timedZ z i (Q:nat->nat) :=
 forall u,Q u+5+lag z i=4^i*(u+4).
Definition dateZ z s := stampZ z (tier s) (age s).
Definition strideZ z i := if i =? S z then 3 else 5.
Lemma time_eq z i Q u : timedZ z i Q -> Q u=stampZ z i u.
Proof. intro H. unfold stampZ. specialize (H u). lia. Qed.
Lemma time_raw z ds : length ds<=3+z -> timedZ z (S (length ds)) (visitDate ds).
Proof.
 intros L u. unfold lag. rewrite (proj2 (Nat.ltb_lt (S (length ds)) (5+z)) ltac:(lia)).
 pose proof (proj2 (family_clock ds u)) as E. unfold afterDate in E. unfold visitDate. lia.
Qed.
Lemma time_step z i Q : S z<=i ->
 timedZ z (3+i) Q -> timedZ z (3+S i) (shiftedDate Q (strideZ z i)).
Proof.
 intros I H u. unfold shiftedDate. specialize (H (parent_age (strideZ z i) u+3)).
 replace (3+S i) with (S (3+i)) by lia. rewrite Nat.pow_succ_r'.
 unfold lag,strideZ,parent_age in *.
 rewrite (proj2 (Nat.ltb_ge (S (3+i)) (5+z)) ltac:(lia)).
 destruct (Nat.eqb_spec i (S z)) as [->|B].
 - rewrite (proj2 (Nat.ltb_lt (3+S z) (5+z)) ltac:(lia)) in H.
   replace (3+S z) with (4+z) in * by lia.
   rewrite Nat.pow_add_r in H|-*. change (4^4) with 256 in *. nia.
 - rewrite (proj2 (Nat.ltb_ge (3+i) (5+z)) ltac:(lia)) in H. nia.
Qed.
Fixpoint ordinary k z :=
 match z with
 | 0=>(thirdLength (fourthAge k),fourthSite k)
 | S j=>let '(m,s):=ordinary k j in let d:=profile k (S j) in
        let r:=amount k (S j) in let u:=limitAt d r m in
        (thirdLength u,update s (4+j) d r m u)
 end.
Fixpoint locateZ z k i b r m s {struct b} :=
 match b with
 | 0=>s
 | S a=>
   let d:=profile k i in let h:=strideZ z i in let u:=limitAt d r m in
   locateZ z k (S i) a (next_input d r h) ((u-h-4)/4) (update s (3+i) d r m u)
 end.
Definition selectZ k z :=
 let '(m,s):=ordinary k z in locateZ z k (S z) (k-7-z) (amount k (S z)) m s.
