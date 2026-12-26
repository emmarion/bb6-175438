From L3 Require lin3e136_foldv lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_row lin3e570_slots lin3e714_reserve lin3e714_train lin3e722_place lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3e727_six lin3e729_caller lin3e729_quiet lin3e731_render lin3e731_turn lin3e731_word lin3e735_fee lin3e735_full lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e42_fast lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e723_intro lin3e136_foldv lin3e731_render lin3e722_place lin3e727_six lin3e731_word lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e41_tow lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok lin3e724_save lin3e729_quiet lin3e729_caller lin3e731_turn lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token rowPrice lin3e271_full.train_cost p4.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY thirdLength.
From L3 Require Import lin3e735_fee lin3e735_full lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Transparent rowPrice.
Lemma just_two d r h G :
 h mod 4=1 ->
 advanceFields d r h 2 (h/2,G,None,None)=
 (S (h/2),middleFee (dP d) (rowPrice d r (S h)),None,Some (savedAt d r h G)).
Proof.
 intro D. assert (N:S h/2=S (h/2)).
 { pose proof (Nat.div_mod h 4 ltac:(lia)).
   pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
   pose proof (Nat.div_mod (S h) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S h) 2 ltac:(lia)). lia. }
 unfold savedAt,rowPrice. rewrite N. reflexivity.
Qed.
Definition fivePaid d r h :=
 forall i,h<i<h+6 -> earlyPrice (dP d) (rowPrice d r i).
Lemma middle_paid d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 -> fivePaid d r h ->
 priceA P (middleFee P (rowPrice d r (S (h+4)))) /\
 priceB P (savedAt d r (h+4) (keptAt d r h)) /\
 residueB P (savedAt d r (h+4) (keptAt d r h))=3.
Proof.
 intros P R D Pay. split.
 - exact (middle_price P _ R D (Pay (S (h+4)) ltac:(lia))).
 - pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
      (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as B.
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   exact (saved_price P _ _ _ R D (Pay (h+4) ltac:(lia)) (Pay (S (h+4)) ltac:(lia)) B).
Qed.
Definition aloneSize P q := S q + (2*P+3) + 3.
Definition leftover b P q s := margin b (p4 P) KV 1 q 3 s.
Theorem count_lone d r u b q s :
 let P:=dP d in let h:=localDate (thirdLength u) in
 9<=u -> u mod 4=3 -> (2<=dlam d)%Z -> RegA P -> P mod 4=0 -> fivePaid d r h ->
 fullRoom b P q -> S q<=limit P -> funding b true P q 3 s ->
 exists a,leftover (b+1) (Pnx P) (aloneSize P q) a /\
 forall xs,vsweepV s (slotItems d r u xs)=vsweepV a xs.
Proof.
 intros P h L D Y R M Pay Room U H.
 assert (E:thirdDate (thirdLength u)=h+4) by (unfold h,localDate,thirdDate;lia).
 assert (N:u-thirdDate (thirdLength u)=2).
 { pose proof (third_tail u L). pose proof (Nat.div_mod u 4 ltac:(lia)).
   unfold thirdDate in *. lia. }
 assert (I:(h+4) mod 4=1).
 { unfold h,localDate. replace (5+4*thirdLength u+4) with (1+(2+thirdLength u)*4) by lia. rewrite Nat.mod_add by lia. reflexivity. }
 destruct (middle_paid d r h R M Pay) as (A & B & Z0).
 destruct (next_marker _ _ _ _ _ Room A H) as (v & V & J).
 destruct Room as (Pos & Size & Bound & _).
 destruct (lone_B (b+1) P (S q) v _ ltac:(lia) Size M (proj1 (proj2 R)) ltac:(lia)
    U B Z0 J) as (a & W & End).
 exists a. split;[exact End|]. intro xs.
 unfold slotItems,returnFields. rewrite N,E,<-kept_gap by exact Y. fold h. rewrite just_two by exact I.
 cbn [addRow marksBefore prepend List.map app vsweepV].
 change (match vmk s (middleFee P (rowPrice d r (S (h+4)))) with
  | Some t=>vsweepV t (Bword P (savedAt d r (h+4) (keptAt d r h))::xs)
  | None=>None end=vsweepV a xs).
 fold P in V,W. rewrite V. cbn [vsweepV]. rewrite W. reflexivity.
Qed.
