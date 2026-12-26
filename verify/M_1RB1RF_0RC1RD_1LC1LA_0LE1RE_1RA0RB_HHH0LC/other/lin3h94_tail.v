From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e451_pairs lin3e478_moves lin3e705_trail lin3b1_jump lin3e0_fastphi lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_place lin3e308_test lin3e326_tokens lin3e368_origin lin3e36_res lin3e36_resK lin3e115_entry lin3e92_inv lin3e83_law lin3e35_kap lin3e477_index lin3e478_seed lin3e478_ratio lin3f01_enter lin3f01_tight lin3h05_origin lin3e227_relay lin3e221_blocks lin3e224_class lin3e223_cycle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leftCountO (o:bool) m := if Nat.even (cntA m o) then 2 else 1.
Definition tailOffsetO o m : Z := ((if Nat.even m then 19 else 17)+4*Z.of_nat (leftCountO o m))%Z.
Definition tailSeedO o m := if Nat.even m then 2*leftCountO o m else 2*leftCountO o m-1.
Definition turnsLeftO o m h := (cntA m o-2*h-leftCountO o m)/2.
Definition trailIndexO ka o h := pairBase ka o h+2.
Lemma seed_casesO o m :
 let k:=m+3 in
 1<=tailSeedO o m<8 /\ bracket (cqK k) (start_at k (tailOffsetO o m)) (tailSeedO o m).
Proof.
 intro k. split.
 - unfold tailSeedO,leftCountO. destruct (Nat.even m),(Nat.even (cntA m o));lia.
 - apply seed_bracket;[unfold k;lia|].
   unfold tailOffsetO,tailSeedO,leftCountO. destruct (Nat.even m),(Nat.even (cntA m o));intuition (try reflexivity;try discriminate).
Qed.
Lemma align_lastO o m i u :
 let k:=m+3 in cntA m o+origin o=i+2+2*u+leftCountO o m ->
 (start_at k (tailOffsetO o m)+8*Z.of_nat u=pK k+6-4*Z.of_nat i)%Z.
Proof.
 intros k E. pose proof (last_margin m o) as H. fold k in H.
 unfold expZ,last_index in H. cbn [Nat.add] in H.
 unfold start_at,tailOffsetO. destruct o;cbn [origin] in E;lia.
Qed.
Lemma fits_endO o m a u :
 let k:=m+3 in 4<=a -> cntA m o+origin o=i0K k+a+2*u+leftCountO o m ->
 fitsK k (a+2*u-1).
Proof.
 intros k A E. pose proof (last_margin m o) as H. fold k in H.
 unfold expZ,last_index,pK in H. unfold fitsK,PbK.
 assert (D:1<=leftCountO o m) by (unfold leftCountO;destruct (Nat.even (cntA m o));lia).
 destruct o;cbn [origin] in E;destruct (Nat.even m);lia.
Qed.
Lemma turns_specO o m h : 2*h+4<=cntA m o ->
 let u:=turnsLeftO o m h in 1<=u /\ cntA m o=2*h+2*u+leftCountO o m.
Proof.
 intros H u. unfold u,turnsLeftO,leftCountO.
 destruct (Nat.even (cntA m o)) eqn:E.
 - apply Nat.even_spec in E. destruct E as [a Ea].
   replace (cntA m o-2*h-2) with ((a-h-1)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
 - assert (T:Nat.odd (cntA m o)=true) by (unfold Nat.odd;rewrite E;reflexivity).
   apply Nat.odd_spec in T. destruct T as [a Ea].
   replace (cntA m o-2*h-1) with ((a-h)*2) by lia.
   rewrite Nat.div_mul by lia. lia.
Qed.
Lemma slot_indexO ka o h :
 i0K ka+4<=firstIndex o h ->
 4<=trailIndexO ka o h /\ firstIndex o h=i0K ka+trailIndexO ka o h /\
 i4K ka (pairBase ka o h)=i0K ka+(trailIndexO ka o h-2) /\
 i0K ka+(trailIndexO ka o h-2)+2=firstIndex o h.
Proof. unfold trailIndexO,pairBase,i4K. lia. Qed.
Theorem placed_trailO o n h t w l Rr c nn :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n o h t (Placed w) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (6*Lp (PK ka)))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (6*Lp (PK ka))) [] (trainRuns (PK ka) w Rr)
   (restAt ka o (cntA (S n) o) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & _ & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[rewrite LpF_eq,LpN_eq;lia|].
 unfold walking. rewrite E,<-train_runs.
 replace (N.of_nat (6*Lp (PK ka)+2)) with (N.of_nat (6*Lp (PK ka))+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
Definition tailAtO o n l h a t (g:N) (R:list run) dst :=
 let m:=S n in let k:=level n in let r:=leftCountO o m in
 let u:=turnsLeftO o m h in let i:=i0K k+(a-2) in
 let ms:=plan k (tailOffsetO o m) (u-1) in
 TrL k (a+2*u) (tailSeedO o m+1) (trlG k g ms) (trlO k i t g [] ms) R
  (residual k (a+2*u) r l) dst.
Definition headFitsO o n h t :=
 let m:=S n in let k:=level n in
 firstRoom k (tailOffsetO o m) (tailSeedO o m) (turnsLeftO o m h-1) t.
Theorem finish_crossO o n l h a t g R c :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> headFitsO o n h t ->
 (L6K k<=g)%N ->
 TrL k a t g [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l h a t g R dst.
Proof.
 intros k i A T X N E Y Fits Pay Start.
 unfold headFitsO in Fits. fold k in Fits.
 set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (fits_endO o m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeftO o m h=u) by reflexivity. destruct u as [|v];[lia|].
 replace (S v-1) with v in Fits by lia.
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 pose proof (tight_ready k _ _ v i t g K B D J Fits H Exp Pay) as Ok.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
 pose proof (plan_length k (tailOffsetO o m) v) as Len.
 rewrite <-Len in Start.
 destruct (trl_era k _ K F (plan k (tailOffsetO o m) v) a t g [] R _ c A
    ltac:(rewrite Len;lia) Exp Ok Start) as (dst & Run & End).
 rewrite Len in End.
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold tailAtO. fold m k i.
 replace (turnsLeftO o m h) with (S v) by lia. replace (S v-1) with v by lia.
 exact End.
Qed.
Lemma head_fullO o n h a t :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) -> (4*2^pK k<=3840*Yq k i (2+t))%Z -> headFitsO o n h t.
Proof.
 intros k i A T X N E Y. unfold headFitsO. fold k.
 set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 exact (room_full k i t _ _ v B D E H Y).
Qed.
Theorem tail_gen o n Q w l Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka (j+2) (S d) -> (4*2^pK ka<=3840*Yq ka j (2+S d))%Z ->
 lin3e368_origin.slot n o h (S d) (Placed w) l (den Rr 0inf) c ->
 exists dst,c -[tm]->* dst /\
  tailAtO o n l h a (S d) (N.of_nat (6*Lp (PK ka))) (trainRuns (PK ka) w Rr) dst.
Proof.
 intros ka k j d h a L Count F Bad Full Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\
   i0K ka+(a-2)=j /\ a<=pairBase ka o k+10).
 { apply correct_dateO in L. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (I1 & A4 & X & Ei & Ea).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 rewrite <-Ei in Bad,Full,Lg,V.
 set (i:=i0K ka+(a-2)) in *.
 assert (V1:valOKh ka i (S d+1)).
 { replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (placed_trailO o n h (S d) w l Rr c (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 Sl) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[apply V;lia|exact Ex|exact Bad]. }
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 pose proof (head_fullO o n h a (S d) A4 ltac:(lia) X N Ex Full) as Fits.
 exact (finish_crossO o n l h a (S d) _ _ c A4 ltac:(lia) X N Ex Price Fits Pay Start).
Qed.
