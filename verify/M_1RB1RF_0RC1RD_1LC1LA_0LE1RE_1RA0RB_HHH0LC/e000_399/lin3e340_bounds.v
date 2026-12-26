From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e340_fee.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma debt_limits a p b c x :
 1000000<=a -> 0<=100*p<=a ->
 0<=b<=x -> 0<=c -> 4*x<=a -> 4*c<=a ->
 0<=debt a p b c x<=33*(a*a).
Proof. unfold debt. intros. nia. Qed.
Lemma net_limits a p l e b c x t :
 1000000<=a -> 0<=100*p<=a -> 3*l=4*a-1 -> 200*(a*a)<=e<=1024*(a*a) ->
 0<=b<=x -> 0<=c -> 4*x<=a -> 4*c<=a ->
 15*(t-6)=net a p l e b c x ->
 let f:=1024*(a*a) in f*f<=t-2<2*(f*f).
Proof.
 intros A P L E B C X Y T f.
 pose proof (debt_limits a p b c x A P B C X Y) as H.
 unfold net in T. fold f in T. set (h:=debt a p b c x) in *.
 assert (Z0: 100000<=f /\ 1024*a<=f /\ 30*h<=f /\ 10000*(2*p+6)<=f)
   by (clear - A H P;unfold f;nia).
 assert (W:0<=x + (8*l+11*p+42) - 3 + (128*a*x+e-h)<=2*f) by (clear - A H P E L X B;unfold f;nia).
 assert (U:0<=30*f*h<=f*f) by (clear - Z0 H;nia).
 assert (V:0<=120*(2*p+6)*(f+1)<=f*f) by (clear - Z0 P;nia).
 assert (J:100000*f<=f*f) by (clear - Z0;nia).
 rewrite Z.pow_2_r in T. lia.
Qed.
