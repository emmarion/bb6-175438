From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r20_round lin3e190_merge lin3e191_boundary lin3e194_cut lin3e399_vo lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stopped_V q V B l r dst :=
 let F:=FVO q in let U:=vOffset q V in
 let j:=stopAt F U in let h:=remGap F U in
 cutoff F j h U /\ (1<=j<=maxSN F)%N /\
 h<4 /\ usedFN F j 1=4%N /\
 (Z.of_N (usedFN F j j)-Z.of_nat h=lin3e194_cut.deficit F U)%Z /\
 dst=scene F j l (B-(cellsFN F j+h)) h r.
Theorem positive_V q V B W n g l r :
 1<=q -> (0<vOffset q V)%Z -> data KV [0] q V B W n g ->
 exists dst, packet KV [0] W l n g r -[tm]->* dst /\ stopped_V q V B l r dst.
Proof.
 intros Q Pos D.
 destruct (discard_V q V B W n g l r Q D) as (s & m & b & K & Limit & U & Cap & Run).
 set (F:=FVO q) in *.
 assert (L:(vOffset q V<=psi F (maxSN F))%Z).
 { pose proof (increasing F s _ K (N.le_refl _) Limit).
   unfold offset in U. lia. }
 destruct (exact_stop _ _ K L) as (Cut & Cost & End).
 set (j:=stopAt F (vOffset q V)) in *.
 set (h:=remGap F (vOffset q V)) in *.
 destruct End as [Z0|(P & Small)].
 - destruct Cut as (_ & A & _). rewrite Z0 in A. unfold offset,psi in A. lia.
 - pose proof (lin3r20_round.round04 F j K (conj P (proj1 Cut))) as [X|X];[lia|].
   eexists. split.
   + eapply evstep_trans;[exact Run|exact (land F j h _ s m b l r B K Cut Limit U Cap)].
   + assert (Small4:h<4) by lia.
     exact (conj Cut (conj (conj P (proj1 Cut)) (conj Small4
       (conj X (conj Cost eq_refl))))).
Qed.
