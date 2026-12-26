From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e584_plan lin3e550_first lin3e634_seed lin3e583_four lin3e637_depth lin3e640_stop lin3e684_depth.
Import ListNotations.
From L3 Require Import lin3e762_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque amount altitude profile dP Pnx.
Definition originD k z := profile k (S z).
Definition originR k z := amount k (S z).
Definition entryPay k z := next_input (originD k z) (originR k z) 3.
Definition exitPayAt k z b := finalPrice (profile k) (S (S z)) (entryPay k z) b.
Definition priceGuard k D z a :=
 match a with
 | 0 => (exists x,firstPrice k x /\ lin3e617_path.clockAt D 10<=x) /\ lin3e617_path.due D 10 /\
         lastPrices (originD k z) (originR k z) 3
 | S b => let d:=profile k (S (S z)+b) in let r:=exitPayAt k z b in
         shiftedFunds z k D b 10 /\ initialBill d r /\ lastPrices d r 5
 end.
Lemma both_regular k i : 7<=k ->
 RegA (dP (profile k i)) /\ RegA (Pnx (dP (profile k i))).
Proof.
 intro K. rewrite price_at. split;[apply regA_PL;lia|exact (regA_PL k (S (4+i)) ltac:(lia))].
Qed.
