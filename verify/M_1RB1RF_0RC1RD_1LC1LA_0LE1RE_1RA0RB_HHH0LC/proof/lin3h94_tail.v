From L3 Require Import b2_to_s3_walk c6_to_z09_h2 e0_to_e0_fastphi e115_to_e211_gate e121_to_e202_path e134_to_i06_rear e137_to_e293_walk
 e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e326_to_e326_convert e37_to_e127_toti e478_to_f03_fits
 e494_to_h10_route e83_to_e105_model e89_to_e701_range.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi.
Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e221_loop lin3e705_trail lin3b1_jump lin3e108_l1s lin3e134_tok lin3e35_kap lin3e477_index lin3e478_seed.
Import lin3e221_loop lin3e451_pairs lin3e478_moves lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e36_resK lin3e115_entry lin3e83_law
 lin3e35_kap lin3e477_index lin3e478_seed lin3e478_ratio lin3f01_tight.
Import ListNotations.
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
(* Moving the head forward by d pairs consumes exactly d turns. *)
Lemma turns_gap o m h k d : h+d=k -> 2*k+4<=cntA m o ->
 turnsLeftO o m h=turnsLeftO o m k+d.
Proof.
 intros E N. destruct (turns_specO o m h ltac:(lia)) as (_ & A).
 destruct (turns_specO o m k N) as (_ & B). lia.
Qed.
Lemma slot_indexO ka o h :
 i0K ka+4<=firstIndex o h ->
 4<=trailIndexO ka o h /\ firstIndex o h=i0K ka+trailIndexO ka o h /\
 firstIndex o h-2=i0K ka+(trailIndexO ka o h-2) /\
 i0K ka+(trailIndexO ka o h-2)+2=firstIndex o h.
Proof. unfold trailIndexO,pairBase. lia. Qed.
Definition tailAtO o n l h a t (g:N) (R:list run) dst :=
 let m:=S n in let k:=level n in let r:=leftCountO o m in
 let u:=turnsLeftO o m h in let i:=i0K k+(a-2) in
 let ms:=plan k (tailOffsetO o m) (u-1) in
 TrL k (a+2*u) (tailSeedO o m+1) (trlG k g ms) (trlO k i t g [] ms) R
  (residual k (a+2*u) r l) dst.
Definition headFitsO o n h t :=
 let m:=S n in let k:=level n in
 firstRoom k (tailOffsetO o m) (tailSeedO o m) (turnsLeftO o m h-1) t.
