From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e30_gen lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e35_hcr lin3e134_fast lin3e134_inst lin3e478_ratio lin3e478_gen lin3e478_seed lin3e108_l1s lin3e83_law.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition plan ka y k := map fst (endW ka y (S k)).
Lemma plan_length ka y k : length (plan ka y k)=S k.
Proof.
 assert (L:forall c p t x a w acc, length (genR c p x t a w acc)=t+length acc).
 { intros c p t. induction t;intros;[reflexivity|].
   cbn [genR]. rewrite IHt. cbn [length]. lia. }
 unfold plan,endW. rewrite map_length,L. cbn [length]. lia.
Qed.
Theorem schedule_ready ka y b k i n g :
 3<=ka -> 1<=b<8 -> bracket (cqK ka) (start_at ka y) b ->
 final_count (cqK ka) (start_at ka y) b k+2<=n ->
 (start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K ka<=g)%N -> trlOK ka i n g (plan ka y k).
Proof.
 intros K B H N X E G. exact (trl_of_chkW ka K _ _ _ n _ g
   (arbitrary_chk ka y b k n B H N) X (le_n n) E G).
Qed.
Theorem schedule_run ka nn y b k a n g objs R lb cf :
 3<=ka -> fitsK ka nn -> 4<=a -> a+2*S k<=nn+1 ->
 let i:=i0K ka+(a-2) in
 1<=b<8 -> bracket (cqK ka) (start_at ka y) b ->
 final_count (cqK ka) (start_at ka y) b k+2<=n ->
 (start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K ka<=g)%N ->
 TrL ka a n g objs R (resS26 lb (chks (P0K ka) (dK ka) (G0K ka) a (S k))) cf ->
 let ms:=plan ka y k in
 exists dst, cf -[tm]->* dst /\ TrL ka (a+2*S k) (trlN n ms) (trlG ka g ms)
   (trlO ka i n g objs ms) R lb dst.
Proof.
 intros K F A D i B H N X E G T ms.
 pose proof (schedule_ready ka y b k i n g K B H N X E G) as J.
 pose proof (plan_length ka y k) as L. fold ms in L,J.
 rewrite <-L in T,D |- *. exact (trl_era ka nn K F ms a n g objs R lb cf A D E J T).
Qed.
Local Opaque final_count endW.
