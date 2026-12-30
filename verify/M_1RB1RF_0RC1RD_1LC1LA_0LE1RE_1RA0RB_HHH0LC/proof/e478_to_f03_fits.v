(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import e134_to_i06_rear e21_to_e196_balance e37_to_e127_toti e478_to_e478_gen e83_to_e105_model e89_to_e701_range.
From L3 Require lin3e221_loop lin3e705_end lin3e134_tok lin3e134_pat.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e478_moves.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e134_fast.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Import lin3e83_law lin3e478_gen lin3e478_seed.
Definition plan ka y k :=
 entries (cqK ka) (2*pK ka+2) (start_at ka y) (initial ka y) (S k).
Lemma plan_length ka y k : length (plan ka y k)=S k.
Proof. induction k; [reflexivity|]. change (S (length (plan ka y k))=S (S k)). now rewrite IHk. Qed.
End lin3e478_moves.

Module lin3f01_tight.
Import lin3e92_inv lin3e83_law lin3e134_fast lin3e134_inst lin3e37_lean lin3e108_l1s lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope Z_scope.
Import lin3e134_tok lin3e134_pat lin3e134_end.
Lemma token_price ka i x a : (3<=ka)%nat -> x+8=pK ka+6-4*Z.of_nat i ->
  0<=expZ (i+2) (a+2) ->
  (5*Yq ka (i+2) (a+2) < 2^pK ka <-> price (cqK ka) a < limit x a).
Proof.
  intros K X E.
  pose proof (scaled_lt ka K (i+2) (a+2) 5 0 E ltac:(lia) ltac:(lia)) as T.
  unfold xiZ in T. rewrite !Z.add_0_r in T.
  replace (a+2-2)%nat with a in T by lia.
  replace (pK ka+6-4*Z.of_nat (i+2)) with x in T by lia. exact T.
Qed.
(* Each step comes with its own price interval. The next entry has at
   least two spare counts, so only the first needs an external room test. *)
Lemma entry_info ka i x m tl : (3<=ka)%nat -> (1<=m)%nat -> bracket (cqK ka) x m ->
  x+8=pK ka+6-4*Z.of_nat i -> expOK i (m+2) ->
  trlOK ka (i+2) (m+1) (L6K ka) tl ->
  head_info ka i m (tag (cqK ka) (2*pK ka+2) x m) tl.
Proof.
  intros Hk M (L & Lo & Hi) X E Tail.
  assert (X3 : 0 <= expZ (i+2) (m+3)) by (unfold expZ, expOK in *; lia).
  apply (read_head ka Hk); [exact M|exact E| | | |exact Tail].
  - apply (proj2 (token_price ka i x m Hk X ltac:(unfold expZ,expOK in *;lia))). exact Lo.
  - replace (m+3)%nat with (m+1+2)%nat by lia.
    apply Z.nlt_ge. rewrite (token_price ka i x (m+1) Hk X ltac:(unfold expZ,expOK in *;lia)).
    rewrite lift_limit,lift_price by lia.
    change (256^Z.of_nat 1) with 256. change (1021^Z.of_nat 1) with 1021. lia.
  - assert (H3 : xiZ ka (i+2) (m+3)=x+8*Z.of_nat (m+1)) by (unfold xiZ; lia).
    rewrite (vdT_s ka Hk _ _ X3), H3;
    replace (m+3-2)%nat with (m+1)%nat by lia;
    unfold tag,vSW,vS,fB,dep; rewrite p2_pow;
    replace (1021 ^ Z.of_nat (m+1)) with (1021 * 1021 ^ Z.of_nat m)
      by (replace (m+1)%nat with (S m) by lia; rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia; reflexivity); reflexivity.
Qed.
Definition firstCount ka y a k := final_count (cqK ka) (start_at ka y) a k.
Definition firstTag ka y a k :=
 tag (cqK ka) (2*pK ka+2) (start_at ka y+8*Z.of_nat k) (firstCount ka y a k).
Definition firstRoom ka y a k n :=
 roomb (2*pK ka+2) n (firstCount ka y a k) (firstTag ka y a k)=true.
Lemma slack_room ka y a k n :
 (firstCount ka y a k+2<=n)%nat -> firstRoom ka y a k n.
Proof.
 intro H. unfold firstRoom,roomb. apply orb_true_iff. left. apply Nat.ltb_lt. lia.
Qed.
Lemma full_room ka y a k n :
 firstTag ka y a k=None -> firstRoom ka y a k n.
Proof.
 intro H. unfold firstRoom,roomb. rewrite H. apply orb_true_r.
Qed.
Lemma plan_cons ka y a k : (1<=a<8)%nat -> bracket (cqK ka) (start_at ka y) a ->
  plan ka y k = (firstCount ka y a k, firstTag ka y a k)::
    entries (cqK ka) (2*pK ka+2) (start_at ka y) (initial ka y) k.
Proof.
  intros A B. pose proof (proj2 (proj2 (all_schedules ka y a k A B))) as T.
  unfold plan. rewrite T. reflexivity.
Qed.
Theorem plan_read ka y a k : forall i,
 (3<=ka)%nat -> (1<=a<8)%nat -> bracket (cqK ka) (start_at ka y) a ->
 start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i ->
 let m:=firstCount ka y a k in let o:=firstTag ka y a k in
 expOK i (m+2) -> exists tl, plan ka y k=(m,o)::tl /\ head_info ka i m o tl.
Proof.
 induction k as [|k IH]; intros i K B H X m o E;
   rewrite (plan_cons _ _ _ _ B H); eexists; split; try reflexivity.
 - destruct (all_schedules ka y a 0 B H) as (M & J & _).
   apply entry_info; [exact K|exact M|exact J|lia|exact E|exact I].
 - destruct (all_schedules ka y a (S k) B H) as (M & J & _).
   apply entry_info; [exact K|exact M|exact J|lia|exact E|].
   pose proof (count_step (cqK ka) (start_at ka y) a k) as D.
   change (firstCount ka y a k+4<=m<=firstCount ka y a k+5)%nat in D.
   destruct (IH (i+2)%nat K B H ltac:(lia) ltac:(unfold expOK in *;lia)) as (tl & P & Read).
   change (trlOK ka (i+2) (m+1) (L6K ka) (plan ka y k)).
   rewrite P. apply (head_ok ka K); [exact Read|lia|unfold expOK in *;lia|lia|left;lia].
Qed.
Theorem tight_ready ka y b k i n g :
 (3<=ka)%nat -> (1<=b<8)%nat -> bracket (cqK ka) (start_at ka y) b ->
 (firstCount ka y b k+1<=n)%nat -> firstRoom ka y b k n ->
 start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i ->
 expOK i (n+1) -> (L6K ka<=g)%N -> trlOK ka i n g (plan ka y k).
Proof.
 intros K B H N R X E G.
 destruct (plan_read ka y b k i K B H X ltac:(unfold expOK in *; lia)) as (tl & P & Read).
 rewrite P. apply (head_ok ka K); [exact Read|lia|exact E|exact G|].
 unfold firstRoom,roomb in R. apply orb_true_iff in R as [R|R]; [left;apply Nat.ltb_lt;exact R|].
 right. destruct (firstTag ka y b k) as [j|]; [left;apply Z.leb_le;exact R|exact I].
Qed.
Lemma price_core k i t x a b :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 a*2^pK k<=b*Yq k i (2+t) ->
 1280*a*limit x t<=b*price (cqK k) t.
Proof.
 intros E X Z0 Y.
 set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)) in *.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 assert (H:0<2^e) by (apply Z.pow_pos_nonneg;lia).
 assert (A:2^pK k=256*(limit x t*2^e)).
 { unfold limit. rewrite <-Z.pow_add_r by lia.
   change 256 with (2^8). rewrite <-Z.pow_add_r by lia.
   f_equal. unfold e. lia. }
 assert (B:5*Yq k i (2+t)=price (cqK k) t*2^e).
 { unfold Yq,price. rewrite p2_pow. fold e.
   replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia. ring. }
 rewrite A in Y.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ H)).
 nia.
Qed.
Lemma price_tight k i t x :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 2^pK k<=1280*Yq k i (2+t) ->
 limit x t<=price (cqK k) t.
Proof.
 intros E X Z0 Y. assert (Y1:1*2^pK k<=1280*Yq k i (2+t)) by lia.
 pose proof (price_core k i t x 1 1280 E X Z0 Y1) as C. lia.
Qed.
Theorem count_tight k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a ->
 expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i ->
 2^pK k<=1280*Yq k i (2+t) ->
 (firstCount k y a v+1<=t)%nat.
Proof.
 intros A B E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & L & _) & _).
 pose proof (price_tight k i t (start_at k y+8*Z.of_nat v) E ltac:(lia) H D) as F.
 unfold firstCount.
 destruct (le_dec t (final_count (cqK k) (start_at k y) a v)) as [J|J].
 - pose proof (below_price _ _ _ _ H J L). lia.
 - lia.
Qed.
Lemma tag_full c p x m :
 0<=x -> 4*limit x (m+1)<=3*price c (m+1) -> tag c p x m=None.
Proof.
 intros X H. unfold tag,vSW.
 replace (p2 (x+8*Z.of_nat (m+1)+2)) with (4*limit x (m+1)).
 2:{ rewrite p2_pow. unfold limit.
     replace (x+8*Z.of_nat (m+1)+2) with (2+(x+8*Z.of_nat (m+1))) by lia.
     rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
 replace (22185*c*(1021*1021^Z.of_nat m)) with (3*price c (m+1)).
 2:{ unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (1021^Z.of_nat 1) with 1021. ring. }
 destruct (Z.leb_spec (4*limit x (m+1)) (3*price c (m+1)));[reflexivity|lia].
Qed.
Lemma price_full k i t x :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 4*2^pK k<=3840*Yq k i (2+t) ->
 4*limit x t<=3*price (cqK k) t.
Proof.
 intros E X Z0 Y. pose proof (price_core k i t x 4 3840 E X Z0 Y) as C. lia.
Qed.
End lin3f01_tight.

Module lin3e706_single.
Import lin3e221_loop lin3e36_res lin3e108_l1s lin3e478_moves lin3e705_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition finalPlan n h := plan (level n) (tailOffset (S n)) (turnsLeft (S n) h-1).
Definition rearRuns n h a t g R :=
 let k:=level n in let i:=i0K k+(a-2) in
 runsL k (trlO k i t g [] (finalPlan n h)) R.
End lin3e706_single.
