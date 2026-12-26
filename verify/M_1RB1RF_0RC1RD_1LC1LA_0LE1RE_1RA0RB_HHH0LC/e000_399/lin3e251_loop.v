From BusyCoq Require TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e8_arith lin3e9_unit lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e236_fresh lin3e236_turns lin3e224_class.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine lin3e228_two lin3e229_window lin3e221_next lin3e224_margin lin3e244_loop lin3e244_two lin3e245_window lin3e245_fire lin3e245_path lin3e38_up lin3e251_loaded lin3e251_rise lin3e236_deposit lin3e250_gaps lin3e236_push lin3e251_resume lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sixteen f x := fourth f (twelve f x).
Definition rebuilt3 ka d z := removelast (newLv (KR (front3 ka)) d (rsOf z)).
Lemma reset_fresh3 ka d z a :
 reset3 ka d (rsOf z) a=freshL (rebuilt3 ka d z) (N.to_nat a).
Proof.
 unfold reset3,freshL,rebuilt3.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N by lia. reflexivity.
Qed.
Lemma rebuilt3_len ka d z : length (rebuilt3 ka d z)=length (rsOf z).
Proof.
 unfold rebuilt3,newLv. rewrite removelast_length,trR_length,map_length. lia.
Qed.
Theorem block128 n N k i t m l Rt r h u rs a c j w w' post :
 let ka:=level n in let z:=fill3 ka r u rs a in let d:=shift3 ka (3+u) r in
 let rs':=rebuilt3 ka d z in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 offers4 ka d z a Rt post ->
 Stack3 n N k i t m l Rt r h u (freshL rs a) c ->
 length rs'=2+length rs /\
 exists R a' dst, post a' R /\
 (p4 (fourthSize ka)<=2*Z.of_N (a'-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat a'))%Z /\
 c -[tm]->+ dst /\
 Stack3 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
   (8+m) l R r h (4+u) (freshL rs' (N.to_nat a')) dst.
Proof.
 intros ka z d rs' E Q W W' J V A L D Y Act H.
 set (k':=twelve fourMore k). set (i':=twelve nextEight i).
 set (t':=twelve twoExtra t).
 assert (J0:2*thrice fourMore k'<=N) by (change (2*fourMore (thrice fourMore k')<=N) in J;unfold fourMore in J |- *;lia).
 destruct (rise_again n N k i t m l Rt r h u rs a c j w w' W W' J0 V A L D Y H)
   as (Al & Pass & Len & mid & Run & Rise).
 fold ka z d in Al,Pass,Len,Rise.
 assert (B:lin3e36_res.i0K ka+3<=2*thrice fourMore k').
 { unfold k',twelve,eight,fourth,thrice,twice,fourMore;lia. }
 assert (M:thrice nextEight i'+16=2*thrice fourMore k'+1).
 { unfold i',k',twelve,eight,fourth,thrice,twice,fourMore,nextEight;lia. }
 assert (WV:window ka (thrice nextEight i') (thrice twoExtra t') j).
 { clear - V A. unfold window,largeExp,margin,smallIndex,i',t',twelve,eight,fourth,thrice,twice,nextEight,twoExtra in *. lia. }
 destruct (resume_again n N k' i' t' (6+m) l Rt r h (3+u) z a w w' mid j post
    B M J WV ltac:(lia) ltac:(lia) (proj1 H) Al Pass Act Rise)
   as (R & a' & dst & Post & G & U & Step & Next).
 rewrite reset_fresh3 in Next.
 split;[unfold rs';rewrite rebuilt3_len;exact Len|].
 exists R,a',dst. exact (conj Post (conj G (conj U
    (conj (progress_trans _ _ _ _ Run Step) Next)))).
Qed.
