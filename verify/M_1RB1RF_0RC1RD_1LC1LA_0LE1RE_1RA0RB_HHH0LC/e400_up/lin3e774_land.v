From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3s7_blk lin3e17_abs lin3e22_climb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_prefix lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e772_stage.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition good p h x :=
 digits p h x /\ 0<=x /\
 ready p h (Z.to_N x) /\ ready p h (Z.to_N (x+scale (S (S p)))).
Lemma pre_stage p x t n M T m :
 (t+n=p)%nat -> M=(S p+t)%nat -> 0<=x -> 0<=T -> T<scale (S M) ->
 1<=m -> T+scale (S (S n))*m=scale t*x+2*scale (S n) ->
 PrefixStage p (Z.to_N x) t n M (Z.to_N T) (Z.to_N m).
Proof.
 intros H J X U V L E. unfold PrefixStage.
 split;[exact H|]. split;[exact J|]. split;[lia|]. split.
 - apply N2Z.inj. rewrite !N2Z.inj_add,!N2Z.inj_mul,!Z2N.id,!p4_NZ by lia. exact E.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact V.
Qed.
Theorem land_before p h x t n M T :
 good p h x -> clock p x t n T -> M=(S p+t)%nat -> 0<=T ->
 exists W, Land M T W.
Proof.
 intros [(Size & Dig) [X [A B]]] C E D.
 pose proof (clock_left p h _ _ _ _ (conj Size Dig) C D) as J.
 destruct C as [P [Def R]].
 assert (U:T<scale (S M)).
 { assert (H:scale n<=scale (S M)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   pose proof (scale_pos t). lia. }
 assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) M)).
 { destruct t as [|t].
   - change (T=x) in R. rewrite R,E,Nat.add_0_r. exact (conj (proj1 (proj2 (proj2 (proj2 A))))
       (proj1 (proj2 (proj2 (proj2 (proj2 A)))))).
   - destruct R as (m & L & Y).
     exact (ready_later p h (S t) n M (Z.to_N T) _ (Z.to_N m) A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P E X D U L Y)). }
 assert (H:(Z.to_N T<p4 (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
 pose proof (landF_gen _ _ (proj1 F) H (proj2 F)) as O. rewrite Z2N.id in O by lia.
 eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem lower_tail p h x t n M T :
 good p h x -> clock p x t n T -> M=(S p+t)%nat -> (h<=n)%nat ->
 -2*scale (S n)<=T<0 ->
 let Y:=Z.to_N (T+scale (S M)) in
 0<=T+scale (S M) /\ CL n M Y /\
 exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Proof.
 intros [(Size & _) [X [_ (H & J & Sz & Mod & _ & Dig & W)]]] [P [Def R]] E Left [Lo Neg] Y.
 destruct t as [|r];[change (T=x) in R;lia|].
 set (t:=S r) in *. destruct R as (m & L & V).
 assert (B:scale (S M)=scale t*scale (S (S p))).
 { rewrite <-scale_add. f_equal. lia. }
 assert (Q:scale (S (S (S n)))<=scale (S M)).
 { unfold scale. apply Z.pow_le_mono_r;clear -E P t;unfold t in *;lia. }
 rewrite (scaleS (S (S n))), (scaleS (S n)) in Q.
 pose proof (scale_pos (S n)) as U.
 assert (Pos:0<=T+scale (S M)) by lia.
 split;[exact Pos|].
 assert (A:BorrowStage p (Z.to_N (x+scale (S (S p)))) t n M Y (Z.to_N m)).
 { assert (V2:T+scale (S M)+scale (S (S n))*m=scale t*(x+scale (S (S p)))+2*scale (S n)).
   { rewrite B. nia. }
   destruct (pre_stage p (x+scale (S (S p))) t n M (T+scale (S M)) m P E ltac:(pose proof (scale_pos (S (S p)));lia)
      Pos ltac:(lia) L V2) as (_ & _ & _ & Eq & Top).
   unfold BorrowStage. split;[exact P|]. split;[exact E|]. split;[lia|].
   split;[exact Eq|]. split;[|exact Top].
   apply N2Z.inj_le. unfold Y. rewrite !N2Z.inj_mul,Z2N.id,p4_NZ by lia.
   change (Z.of_N 8) with 8. change (Z.of_N 15) with 15. fold (scale n).
   rewrite (scaleS n) in Lo,U,Q. lia. }
 exact (borrow_from p h h 1 _ ltac:(lia) ltac:(lia) ltac:(lia) Sz Mod Dig W t n M Y _ A ltac:(unfold t;lia) Left).
Qed.
