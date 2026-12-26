From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e259_index lin3e504_hist lin3e505_pay lin3e548_cut lin3e668_law lin3e720_law lin3e534_land lin3e223_place lin3e257_gate lin3e257_measured lin3e27_merge lin3e9_unit lin3e257_budget lin3e257_forget lin3e288_reserve lin3e505_step lin3e551_gap lin3e557_fields lin3e720_land lin3e722_price.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition largeGap k u :=
 let d:=rootAge u in let P:=upperP k in
 Z.to_N ((128*4^Z.of_nat P+1)*exitPay k (2*d+1) (S d)+OGc (S P) (KR P) true)%Z.
Lemma two_updates ka q v : 6<=ka ->
 snd (atR (lowD ka 3) 2 (lin3e504_hist.due ka q,v))=advance ka (S q) (advance ka q v).
Proof.
 intro K. unfold advance. rewrite !lin3e504_hist.due_step by exact K. reflexivity.
Qed.
Lemma two_slots f a b d G :
 localNext f b (localNext f a (d,G,None,None)) =
 (S d,Z.to_N ((128*4^Z.of_nat (dP f)+1)*outR f b (S d)+OGc (S (dP f)) (KR (dP f)) true)%Z,None,
   Some (save (dP f) G (outR f a d) (outR f b (S d)))).
Proof. reflexivity. Qed.
Theorem second_phase k C :
 let u:=S (finalCall C) in
 6<=k -> 12<=C -> C mod 4=2 ->
 slots k C=(S (rootAge u),largeGap k u,None,Some (lin3e720_law.merged k u)).
Proof.
 intros u K L H. unfold slots. rewrite tail_phase,H by exact L. fold u.
 unfold launch. rewrite two_updates by exact K.
 rewrite (proj1 (markers_four (S (S u)))).
 set (d:=rootAge u).
 replace (4*S (S u)) with (2*d) by (unfold d,rootAge;lia).
 replace (S (2*d)) with (2*d+1) by lia.
 unfold advance. rewrite two_slots. unfold largeGap,lin3e720_law.merged,exitPay. reflexivity.
Qed.
Lemma second_dates C :
 let d:=rootAge (S (finalCall C)) in
 12<=C -> C mod 4=2 -> 2<=d /\ C=2*d+2.
Proof.
 intros d L H. unfold d,rootAge,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Theorem two_prices k C :
 let d:=rootAge (S (finalCall C)) in let P:=upperP k in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=2 ->
 earlyPrice P (exitPay k (2*d) d) /\ earlyPrice P (exitPay k (2*d+1) (S d)).
Proof.
 intros d P K F L H. destruct (second_dates C L H) as [A E]. fold d in A,E.
 pose proof (earlier k C (2*d) K F ltac:(lia) ltac:(lia)) as X.
 pose proof (earlier k C (2*d+1) K F ltac:(lia) ltac:(lia)) as Y.
 replace (markerAt 2 (2*d)) with d in X by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=1);lia).
 replace (markerAt 2 (2*d+1)) with (S d) in Y by (unfold markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply Nat.div_unique with (r:=0);lia).
 exact (conj X Y).
Qed.
