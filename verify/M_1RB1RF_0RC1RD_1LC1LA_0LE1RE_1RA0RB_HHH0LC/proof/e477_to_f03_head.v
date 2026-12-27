(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e26_to_e485_digits e33_to_e115_p10 e36_to_e78_old e451_to_e451_guard e74_to_e196_spill
 e79_to_e455_front e82_to_e456_cap e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e368_origin lin3e705_end.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e478_moves.
Import lin3r_rules lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e30_gen lin3e92_inv lin3e37_lean lin3e35_hcr lin3e134_fast lin3e134_inst
 lin3e478_ratio lin3e478_gen lin3e478_seed lin3e108_l1s lin3e83_law.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition plan ka y k := map fst (endW ka y (S k)).
Lemma plan_length ka y k : length (plan ka y k)=S k.
Proof.
 assert (L:forall c p t x a w acc, length (genR c p x t a w acc)=t+length acc).
 { intros c p t. induction t;intros;[reflexivity|].
   cbn [genR]. rewrite IHt. cbn [length]. lia. }
 unfold plan,endW. rewrite map_length,L. cbn [length]. lia.
Qed.
Local Opaque final_count endW.
End lin3e478_moves.

Module lin3e706_single.
Import lin3e221_loop lin3e36_res lin3e108_l1s lin3e478_moves lin3e705_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition finalPlan n h := plan (level n) (tailOffset (S n)) (turnsLeft (S n) h-1).
Definition rearRuns n h a t g R :=
 let k:=level n in let i:=i0K k+(a-2) in
 runsL k (trlO k i t g [] (finalPlan n h)) R.
End lin3e706_single.

Module lin3e705_price.
Import lin3e92_inv lin3e83_law lin3e478_ratio lin3e478_gen lin3e478_seed.
Local Open Scope Z_scope.
Lemma price_block k i t x :
 (1<=t)%nat -> expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 2^pK k<=160*Yq k i (2+t) ->
 limit x (t-1)<=price (cqK k) (t-1).
Proof.
 intros T E X Z0 Y.
 set (b:=Z.of_nat (t-1)) in *.
 set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)) in *.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 assert (H:0<2^e) by (apply Z.pow_pos_nonneg;lia).
 assert (A:2^pK k=65536*(limit x (t-1)*2^e)).
 { unfold limit. rewrite <-Z.pow_add_r by lia.
   change 65536 with (2^16). rewrite <-Z.pow_add_r by lia.
   f_equal. unfold e. lia. }
 assert (B:5*Yq k i (2+t)=1021*(price (cqK k) (t-1)*2^e)).
 { unfold Yq,price. rewrite p2_pow. fold e.
   replace (Z.of_nat (2+t-2)) with (1+Z.of_nat (t-1)) by lia.
   rewrite Z.pow_add_r by lia. change (1021^1) with 1021. ring. }
 rewrite A in Y.
 assert (L:0<limit x (t-1)) by (unfold limit;apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ H)).
 pose proof (Z.mul_pos_pos _ _ L H). lia.
Qed.
Theorem count_room k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a ->
 (1<=t)%nat -> expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i ->
 2^pK k<=160*Yq k i (2+t) ->
 (final_count (cqK k) (start_at k y) a v+2<=t)%nat.
Proof.
 intros A B T E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & L & _) & _).
 pose proof (price_block k i t (start_at k y+8*Z.of_nat v) T E ltac:(lia) H D) as F.
 destruct (le_dec (t-1) (final_count (cqK k) (start_at k y) a v)) as [J|J].
 - pose proof (below_price _ _ _ _ H J L). lia.
 - lia.
Qed.
End lin3e705_price.

Module lin3e705_trail.
Import lin3e83_law lin3e108_l1s lin3e134_fast lin3e478_ratio lin3e478_seed lin3e478_moves.
Local Open Scope nat_scope.
Lemma gen_end c p t : forall x a w pre b o r n,
 trlN n (map fst (genR c p x t a w (pre++[(b,o,r)])))=b+1.
Proof.
 induction t as [|t IH];intros.
 - cbn [genR]. induction pre as [|[[d e] f] pre I] in n|-*.
   + reflexivity.
   + cbn [app map fst trlN]. apply I.
 - cbn [genR]. apply (IH _ _ _ (_::pre)).
Qed.
Theorem last_count k y a v n : 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 trlN n (plan k y v)=a+1.
Proof.
 intros A B. unfold plan,endW. cbn [genR].
 pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
 change (1021^Z.of_nat 0)%Z with 1%Z in T. unfold start_at in T. rewrite T.
 apply (gen_end _ _ _ _ _ _ []).
Qed.
End lin3e705_trail.

Module lin3f01_tight.
Import lin3e92_inv lin3e83_law lin3e134_fast lin3e134_inst lin3e37_lean lin3e108_l1s lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope Z_scope.
Lemma head_tight c p X m o W tl :
 chkW c p X (m+2) ((m,o,W)::tl)=true -> roomb p (m+1) m o=true ->
 chkW c p X (m+1) ((m,o,W)::tl)=true.
Proof.
 cbn [chkW]. intros H R.
 apply andb_true_iff in H. destruct H as [H F].
 apply andb_true_iff in H. destruct H as [H E].
 apply andb_true_iff in H. destruct H as [H D].
 apply andb_true_iff in H. destruct H as [H C].
 apply andb_true_iff in H. destruct H as [A B].
 rewrite A,C,R,E,F.
 replace (m <? m+1)%nat with true by (symmetry;apply Nat.ltb_lt;lia).
 reflexivity.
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
Theorem tight_chk ka y a k n :
 (1<=a<8)%nat -> bracket (cqK ka) (start_at ka y) a ->
 (firstCount ka y a k+1<=n)%nat -> firstRoom ka y a k n ->
 chkW (cqK ka) (2*pK ka+2) (start_at ka y+8*Z.of_nat (S k)) n (endW ka y (S k))=true.
Proof.
 intros A B N R.
 destruct (all_schedules ka y a k A B) as (_ & _ & (tl & E) & C).
 replace (start_at ka y+8*Z.of_nat (S k)) with (start_at ka y+8*Z.of_nat k+8) by lia.
 fold (firstCount ka y a k) in E,C. set (m:=firstCount ka y a k) in *.
 destruct (le_lt_dec (m+2) n) as [L|L];[exact (C n L)|].
 assert (X:n=(m+1)%nat) by lia. subst n.
 pose proof (C (m+2)%nat (le_n _)) as H. rewrite E in H |- *. unfold entry in H |- *.
 apply head_tight;[exact H|]. exact R.
Qed.
Theorem tight_ready ka y b k i n g :
 (3<=ka)%nat -> (1<=b<8)%nat -> bracket (cqK ka) (start_at ka y) b ->
 (firstCount ka y b k+1<=n)%nat -> firstRoom ka y b k n ->
 start_at ka y+8*Z.of_nat (S k)=pK ka+6-4*Z.of_nat i ->
 expOK i (n+1) -> (L6K ka<=g)%N -> trlOK ka i n g (plan ka y k).
Proof.
 intros K B H N R X E G. exact (trl_of_chkW ka K _ _ _ n _ g
   (tight_chk ka y b k n B H N R) X (le_n n) E G).
Qed.
Lemma price_tight k i t x :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 2^pK k<=1280*Yq k i (2+t) ->
 limit x t<=price (cqK k) t.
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
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ H)). lia.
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
 assert (G:4*limit x t*2^e<=3*price (cqK k) t*2^e) by lia.
 exact (proj2 (Z.mul_le_mono_pos_r _ _ _ H) G).
Qed.
End lin3f01_tight.

Module lin3f01_trail.
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law lin3e108_l1s lin3e37_lean lin3e137_cnt lin3e368_origin lin3e451_pairs
 lin3e478_moves lin3e705_price lin3e705_trail lin3e705_end lin3f01_tight.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tailAt n l h a t (g:N) (R:list run) dst :=
 let m:=S n in let k:=level n in let r:=leftCount m in
 let u:=turnsLeft m h in let i:=i0K k+(a-2) in
 let ms:=plan k (tailOffset m) (u-1) in
 TrL k (a+2*u) (tailSeed m+1) (trlG k g ms) (trlO k i t g [] ms) R
  (residual k (a+2*u) r l) dst.
Definition headFits n h t :=
 let m:=S n in let k:=level n in
 firstRoom k (tailOffset m) (tailSeed m) (turnsLeft m h-1) t.
Theorem finish_cross n l h a t g R c :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> headFits n h t ->
 (L6K k<=g)%N ->
 TrL k a t g [] R (restAt k false (cntA (S n) false) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAt n l h a t g R dst.
Proof.
 intros k i A T X N E Y Fits Pay Start.
 unfold headFits in Fits. fold k in Fits.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (fits_end m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeft m h=u) by reflexivity. destruct u as [|v];[lia|].
 replace (S v-1) with v in Fits by lia.
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 pose proof (tight_ready k _ _ v i t g K B D J Fits H Exp Pay) as Ok.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCount m-2*h) with (2*S v+leftCount m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCount m) K) in Start.
 pose proof (plan_length k (tailOffset m) v) as Len.
 rewrite <-Len in Start.
 destruct (trl_era k _ K F (plan k (tailOffset m) v) a t g [] R _ c A
    ltac:(rewrite Len;lia) Exp Ok Start) as (dst & Run & End).
 rewrite Len in End.
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold tailAt. fold m k i.
 replace (turnsLeft m h) with (S v) by lia. replace (S v-1) with v by lia.
 exact End.
Qed.
Lemma head_slack n h a t :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=160*Yq k i (2+t))%Z -> headFits n h t.
Proof.
 intros k i A T X N E Y. unfold headFits. fold k.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 apply slack_room. unfold firstCount. exact (count_room k i t _ _ v B D T E H Y).
Qed.
End lin3f01_trail.

Module lin3e477_count.
Import lin3e137_cnt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem pair_selected m irr :
 Nat.even (cntA m irr) =
 (if Bool.eqb (Nat.even m) irr then negb (Nat.odd (hf m)) else Nat.odd (hf m)).
Proof.
 unfold cntA. rewrite <-kL_par. pose proof (kL_ge m).
 destruct (Nat.even m),irr;cbn [Bool.eqb];try reflexivity.
 - replace (kL m) with (S (kL m-1)) at 2 by lia.
   rewrite Nat.even_succ. unfold Nat.odd. now rewrite Bool.negb_involutive.
 - apply Nat.even_succ.
Qed.
End lin3e477_count.

Module lin3e706_shape.
Import lin3e221_loop lin3e36_res lin3e92_inv lin3e137_cnt lin3e368_origin lin3e705_end lin3e96_ind lin3e477_count.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition endIndex m := nnL m+1-leftCount m.
Lemma stack_eq m :
 cntA m false=i0K (S m+2)+nnL m+1.
Proof.
 pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
 unfold nnL,cntA,i0K. unfold kL in *. destruct (Nat.even m);lia.
Qed.
Lemma terminal_index n h a :
 let m:=S n in let k:=level n in
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 a+2*turnsLeft m h=endIndex m.
Proof.
 intros m k H C. destruct (turns_spec m h C) as (_ & T).
 pose proof (stack_eq m) as Z. change (cntA m false=i0K k+nnL m+1) in Z.
 unfold endIndex,firstIndex,origin in *. lia.
Qed.
Lemma final_exp m :
 let k:=S m+2 in let a:=endIndex m in
 expOK (i0K k+(a-2)) (tailSeed m+1+1).
Proof.
 intros k a. pose proof (kL_ge m).
 pose proof (Nat.Div0.mul_div_le k 2).
 unfold expOK,a,endIndex,nnL,tailSeed,leftCount,k,i0K in *.
 unfold kL in *. destruct (Nat.even (cntA m false)),(Nat.even m);lia.
Qed.
End lin3e706_shape.

Module lin3e477_pair.
Import lin3e83_law lin3e134_tok lin3e451_guard lin3e477_index lin3e92_crossz.
Local Open Scope Z_scope.
Lemma last_prices m irr :
 let ka:=(m+3)%nat in let i:=last_index m irr in
 (if Nat.even m then 5*Yq ka i 2<2^pK ka else 4*2^pK ka<=15*Yq ka i 2) /\
 4*2^pK ka<=15*Yq ka i 3.
Proof.
 intros ka i. pose proof (last_exp m irr) as E. fold i in E.
 pose proof (final_scale m irr) as F. cbv zeta in F. fold ka i in F.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (X:0<=expZ i (S 2)) by (unfold expZ in *;lia).
 pose proof (Yq_j1 ka K i 2 (le_n _) X) as J.
 assert (B:64<=uK ka) by (change (4^3<=4^Z.of_nat ka);apply Z.pow_le_mono_r;lia).
 assert (P:0<2^expZ i 2) by (apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ P) B) as D.
 assert (Y:Yq ka i 2=2^expZ i 2*(87*1479)+2^expZ i 2*uK ka*(30*1479)).
 { unfold Yq. rewrite p2_pow.
   change (1479*cqK ka*1*2^expZ i 2=2^expZ i 2*(87*1479)+2^expZ i 2*uK ka*(30*1479)). unfold cqK. ring. }
 rewrite Z.mul_assoc in F. destruct (Nat.even m);split;lia.
Qed.
Lemma beyond_first ka i :
 (3<=ka)%nat -> 4*2^pK ka<=15*Yq ka i 3 ->
 forall j, (3<=j)%nat -> 0<=expZ i j ->
 tokJ ka i j<=14 /\ ~capK ka<=tokJ ka i j.
Proof.
 intros K H j J. assert (P:0<2^pK ka) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 induction J as [|j J IH];intro X.
 - rewrite (full_Y ka K i 3 ltac:(lia) X),(cross_Y ka K i 3 ltac:(lia) X). lia.
 - pose proof (Yq_j1 ka K i j ltac:(lia) X) as D.
   pose proof (IH ltac:(unfold expZ in *;lia)) as [B _].
   rewrite (full_Y ka K i j ltac:(lia) ltac:(unfold expZ in *;lia)) in B.
   rewrite (full_Y ka K i (S j) ltac:(lia) X),(cross_Y ka K i (S j) ltac:(lia) X). lia.
Qed.
Theorem last_pair_split m irr :
 let ka:=(m+3)%nat in let i:=last_index m irr in
 (if Nat.even m then capK ka<=tokJ ka i 2 else tokJ ka i 2<=14) /\
 forall j, (2<=j)%nat -> 0<=expZ i j ->
 (capK ka<=tokJ ka i j <-> Nat.even m=true /\ j=2%nat).
Proof.
 intros ka i. assert (K:(3<=ka)%nat) by (unfold ka;lia).
 destruct (last_prices m irr) as [H B]. fold ka i in H,B.
 assert (E:0<=expZ i 2) by (unfold i;pose proof (last_exp m irr);lia).
 destruct (Nat.even m).
 - split;[apply (proj2 (cross_Y ka K i 2 (le_n _) E));exact H|].
   intros j J X. destruct (Nat.eq_dec j 2) as [->|N].
   + rewrite (cross_Y ka K i 2 (le_n _) E). tauto.
   + pose proof (proj2 (beyond_first ka i K B j ltac:(lia) X)). tauto.
 - split;[exact (proj1 (no_first ka i K E H 2 (le_n _) E))|].
   intros j J X. pose proof (proj2 (no_first ka i K E H j J X)). intuition discriminate.
Qed.
End lin3e477_pair.

Module lin3i05_pinch.
Import lin3r_rules lin3e36_res lin3e92_inv lin3e83_law lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e478_moves lin3e96_ind lin3e196_train
 lin3e452_place lin3e453_spec lin3e453_join lin3e455_front lin3e477_index lin3e477_pair lin3e705_end lin3e706_shape lin3e221_loop lin3f01_trail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma pair_index n h a :
 let m:=S n in let k:=level n in
 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false -> leftCount m=2 ->
 a+2*turnsLeft m h=nnL m-1 /\ 5<=nnL m /\ i0K k+(nnL m-3)+2=last_index m false.
Proof.
 intros m k A4 I N Two. destruct (turns_spec m h N) as (U1 & T).
 pose proof (stack_eq m) as Z. change (S m+2) with k in Z.
 unfold firstIndex,origin,last_index in *. cbv zeta in T. lia.
Qed.
Theorem pair_pinch n Fb h a t g R c :
 let m:=S n in let k:=level n in
 let ms:=plan k (tailOffset m) (turnsLeft m h-1) in
 let i:=i0K k+(nnL m-3) in
 Nat.even m=false -> leftCount m=2 -> 4<=a ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 tailAt n (Lres m Fb) h a t g R c ->
 exists dst gz,c -[tm]->+ dst /\ (3*Z.of_nat gz=14-tokJ k (i+2) 2)%Z /\
  Swept m Fb (last_side k gz (remaining_side k i 4 (trlG k g ms)
     (runsL k (trlO k (i0K k+(a-2)) t g [] ms) R))) dst.
Proof.
 intros m k ms i E Two A4 I N Start.
 destruct (pair_index n h a A4 I N Two) as (Ea & N5 & Li). fold m k in Ea,N5,Li.
 unfold tailAt in Start. cbv zeta in Start. fold m k ms in Start.
 rewrite Ea,Two in Start. unfold tailSeed in Start. rewrite E,Two in Start.
 change (2*2-1+1) with 4 in Start.
 pose proof (last_pair_split m false) as (Z & _). cbv zeta in Z. rewrite E in Z.
 replace (m+3) with k in Z by (unfold k,level,m;lia). rewrite <-Li in Z.
 destruct (zero_to_pinch m Fb (nnL m-1) 4 (trlG k g ms) (runsL k (trlO k (i0K k+(a-2)) t g [] ms) R) c
   ltac:(lia) ltac:(lia)) as (mid & P & TZ).
 - unfold expOK. lia.
 - replace (nnL m-1-2) with (nnL m-3) by lia. exact Z.
 - exact Start.
 - assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite E;reflexivity).
   destruct (sweep_zero m Fb (nnL m-1) 4 _ _ mid O TZ) as (gz & G & Sw).
   replace (nnL m-1-2) with (nnL m-3) in G,Sw by lia.
   exists mid,gz. exact (conj P (conj G Sw)).
Qed.
End lin3i05_pinch.

Module lin3f03_fits.
Import lin3e92_inv lin3e83_law lin3e134_tok lin3e134_fast lin3e478_ratio lin3e478_gen lin3e478_seed lin3f01_tight.
Local Open Scope Z_scope.
Lemma tag_fits c p n x m :
 0<=x -> 2<=p -> 5*limit x (m+1)<=4*price c (m+1) ->
 roomb p n m (tag c p x m)=true.
Proof.
 intros X P H. unfold roomb. apply orb_true_iff. right. unfold tag,vSW.
 set (Y:=x+8*Z.of_nat (m+1)).
 assert (L:limit x (m+1)=2^Y) by reflexivity.
 assert (E4:p2 (Y+2)=4*2^Y).
 { rewrite p2_pow. replace (Y+2) with (2+Y) by lia.
   rewrite (Z.pow_add_r 2 2) by (unfold Y;lia). reflexivity. }
 assert (E3:22185*c*(1021*1021^Z.of_nat m)=3*price c (m+1)).
 { unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (1021^Z.of_nat 1) with 1021. ring. }
 rewrite E4,E3. rewrite L in H.
 destruct (Z.leb_spec (4*2^Y) (3*price c (m+1))) as [F|F];[reflexivity|].
 apply Z.leb_le.
 set (D:=4*2^Y-3*price c (m+1)) in *.
 assert (Y8:8<=Y) by (unfold Y;lia).
 assert (S2:2^Y=4*2^(Y-2)).
 { replace Y with (2+(Y-2)) at 1 by lia. rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
 assert (Dle:D<=2^(Y-2)) by (unfold D;lia).
 assert (El:Elean D<=Y-3).
 { unfold Elean. destruct (Z.eqb_spec D 1) as [E|E];[lia|].
   assert (Q:Z.log2 (D-1)<Y-2) by (apply Z.log2_lt_pow2;unfold D in *;lia). lia. }
 assert (Hh:2<=(Y-Elean D+1)/2) by (apply Z.div_le_lower_bound;lia).
 lia.
Qed.
Lemma price_fits k i t x :
 expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 2^pK k<=1024*Yq k i (2+t) ->
 5*limit x t<=4*price (cqK k) t.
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
 assert (G:5*limit x t*2^e<=4*price (cqK k) t*2^e) by lia.
 exact (proj2 (Z.mul_le_mono_pos_r _ _ _ H) G).
Qed.
Theorem room_fits k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a ->
 expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i ->
 2^pK k<=1024*Yq k i (2+t) ->
 firstRoom k y a v t.
Proof.
 intros A B E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & _) & _).
 assert (Pos:0<2^pK k) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Yp:0<Yq k i (2+t)) by lia.
 pose proof (count_tight k i t y a v A B E X ltac:(lia)) as J.
 destruct (le_lt_dec (firstCount k y a v+2) t) as [L|L];[exact (slack_room _ _ _ _ _ L)|].
 assert (Ec:firstCount k y a v=(t-1)%nat) by lia.
 unfold firstRoom,firstTag. rewrite Ec.
 apply tag_fits;[exact H|unfold pK;lia|].
 replace (t-1+1)%nat with t by lia.
 exact (price_fits k i t (start_at k y+8*Z.of_nat v) E ltac:(lia) H D).
Qed.
End lin3f03_fits.

Module lin3f03_head.
Import lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law lin3e137_cnt lin3e368_origin lin3e705_end lin3f01_tight lin3f01_trail lin3f03_fits.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma head_four n h a t :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) ->
 ((2^pK k<=1280*Yq k i (1+t))%Z \/ (2^pK k<=1024*Yq k i (2+t))%Z) ->
 headFits n h t.
Proof.
 intros k i A T X N E Y. unfold headFits. fold k.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 destruct Y as [Y|Y].
 - apply slack_room.
   assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;lia).
   replace (1+t) with (2+(t-1)) in Y by lia.
   pose proof (count_tight k i (t-1) _ _ v B D E1 H Y). lia.
 - exact (room_fits k i t _ _ v B D E H Y).
Qed.
End lin3f03_head.
