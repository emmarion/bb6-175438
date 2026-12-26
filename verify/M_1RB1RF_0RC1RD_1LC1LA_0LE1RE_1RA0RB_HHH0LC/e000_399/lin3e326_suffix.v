From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e30_gen.
Import ListNotations.
From L3 Require Import lin3e78_old lin3e79_pop lin3e16_res lin3e21_res lin3e35_hcr.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition last_left ka a l :=
 resN l [(nk (P0K ka) (dK ka) (G0K ka) a,Wk (P0K ka) (dK ka) (G0K ka) a)].
Lemma tail_chunks ka l k a : 3<=ka ->
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) (2*k+1)))=
 resS26 (last_left ka (a+2*k) l) (chks (P0K ka) (dK ka) (G0K ka) a k).
Proof.
 intro H. revert a. induction k as [|k IH];intro a.
 - replace (a+2*0) with a by lia. change (2*0+1) with 1. cbn [seq map]. rewrite (proj1 (lin3e79_pop.chk_shift ka a H)). reflexivity.
 - replace (2*S k+1) with (S (S (2*k+1))) by lia.
   cbn [seq map]. rewrite (proj1 (lin3e79_pop.chk_shift ka a H)).
   replace (S (i0K ka+a)) with (i0K ka+S a) by lia.
   rewrite (proj1 (lin3e79_pop.chk_shift ka (S a) H)).
   replace (S (i0K ka+S a)) with (i0K ka+S (S a)) by lia.
   cbn [resN chks chk6 resS26]. rewrite IH.
   replace (a+2*S k) with (S (S a)+2*k) by lia. reflexivity.
Qed.
Lemma tail_pending ka N l k a u :
 3<=ka -> 2*k+1=i0K ka+a -> N=2*k+2*u+1 ->
 pending ka N k l=
 resS26 (last_left ka (a+2*u) l) (chks (P0K ka) (dK ka) (G0K ka) a u).
Proof.
 intros K E L. unfold pending. rewrite E. replace (N-2*k) with (2*u+1) by lia.
 exact (tail_chunks ka l u a K).
Qed.
