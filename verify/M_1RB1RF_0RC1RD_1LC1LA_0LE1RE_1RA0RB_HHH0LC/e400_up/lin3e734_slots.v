From L3 Require lin3e136_foldv lin3e20_zone lin3e257_budget lin3e41_tow lin3e42_fast lin3e525_tick lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_slots lin3e727_six lin3e729_caller lin3e729_quiet lin3e731_turn lin3e731_word lin3e734_pair lin3e734_prices lin3e734_scale.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e42_fast.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e136_foldv lin3e727_six lin3e731_word.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e257_budget lin3e525_tick lin3e565_seed lin3e565_tail lin3e566_core lin3e570_slots lin3e570_block lin3e729_quiet lin3e729_caller lin3e731_turn lin3e734_scale lin3e734_pair lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e734_prices.
Local Open Scope nat_scope.
Definition fieldItems d (v:fields) xs :=
 let '(_,g,a,b):=v in addRow (dP d) [g] a b xs.
Lemma three_quiet d r h :
 h mod 4=1 ->
 advanceFields d r (h+4) 3 ((h+4)/2,keptAt d r h,None,None)=
 ((h+4+3)/2,sixGap (dP d),Some (feeAt d r (h+4)),
   Some (savedAt d r (h+4) (keptAt d r h))).
Proof.
 intro D. apply row_slots. rewrite Nat.add_mod by lia. rewrite D. reflexivity.
Qed.
Theorem returned_slots d r h b q s :
 let P:=dP d in
 h mod 4=1 -> RegA P -> P mod 4=0 -> paidWindow d r h ->
 upRoom b P q -> funding b false P q 3 s ->
 exists a, funding (b+1) true (Pnx P) (overSlots P q) 3 a /\
 forall xs,vsweepV s (fieldItems d
   (advanceFields d r (h+4) 3 ((h+4)/2,keptAt d r h,None,None)) xs)=vsweepV a xs.
Proof.
 intros P D R M Pay Room H. rewrite three_quiet by exact D.
 destruct (from_previous d r h R M Pay) as (A & B & E).
 exact (count_slots _ _ _ _ _ _ Room (proj1 (proj2 R)) A B E H).
Qed.
Theorem count_return d r u b q s :
 let P:=dP d in let h:=localDate (thirdLength u) in
 9<=u -> u mod 4=0 -> (2<=dlam d)%Z -> RegA P -> P mod 4=0 -> paidWindow d r h ->
 upRoom b P q -> funding b false P q 3 s ->
 exists a, funding (b+1) true (Pnx P) (overSlots P q) 3 a /\
 forall xs,vsweepV s (slotItems d r u xs)=vsweepV a xs.
Proof.
 intros P h L D Y R M Pay Room H.
 assert (E:thirdDate (thirdLength u)=h+4) by (unfold h,localDate,thirdDate;lia).
 assert (N:u-thirdDate (thirdLength u)=3).
 { pose proof (third_tail u L). pose proof (Nat.div_mod u 4 ltac:(lia)).
   unfold thirdDate in *. lia. }
 assert (I:h mod 4=1) by (unfold h,localDate;rewrite Nat.add_mod,Nat.mul_mod by lia;cbn;lia).
 unfold slotItems,returnFields. rewrite N,E,<-kept_gap by exact Y.
 exact (returned_slots _ _ h _ _ _ I R M Pay Room H).
Qed.
