From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e30_gen.
Import ListNotations.
From L3 Require Import lin3e78_old lin3e79_pop lin3e16_res lin3e35_hcr.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition residual ka a r l :=
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) r)).
Lemma pair_suffix ka l k a r : 3<=ka ->
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) (2*k+r)))=
 resS26 (residual ka (a+2*k) r l) (chks (P0K ka) (dK ka) (G0K ka) a k).
Proof.
 intro H. revert a. induction k as [|k IH];intro a.
 - replace (a+2*0) with a by lia. reflexivity.
 - replace (2*S k+r) with (S (S (2*k+r))) by lia.
   cbn [seq map]. rewrite (proj1 (lin3e79_pop.chk_shift ka a H)).
   replace (S (i0K ka+a)) with (i0K ka+S a) by lia.
   rewrite (proj1 (lin3e79_pop.chk_shift ka (S a) H)).
   replace (S (i0K ka+S a)) with (i0K ka+S (S a)) by lia.
   cbn [resN chks chk6 resS26]. rewrite IH.
   replace (a+2*S k) with (S (S a)+2*k) by lia. reflexivity.
Qed.
