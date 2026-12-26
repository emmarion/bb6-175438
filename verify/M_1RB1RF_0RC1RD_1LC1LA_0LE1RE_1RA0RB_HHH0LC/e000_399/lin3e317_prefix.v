From L3 Require lin3e258_scale lin3e259_shape lin3e263_rule lin3e263_tick lin3e281_clear lin3e283_age lin3e283_scheme lin3e287_test lin3e288_table lin3e299_pay lin3e313_column lin3e313_peel lin3e317_one lin3e317_sent lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e299_pay lin3e259_shape lin3e283_scheme lin3e263_tick lin3e258_scale lin3e263_rule lin3e281_clear lin3e283_age lin3e313_peel lin3e313_column lin3e287_test lin3e288_table lin3e317_sent lin3e317_one.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint last_reset h (D:nat->ldat) z Q r :=
 match h with
 | 0=>carry_top (D 0) z Q r
 | S k=>last_reset k (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Definition cash h D z Q r := snd (fst (target h D z Q r)).
Definition amount h D z Q r := snd (target h D z Q r).
Local Opaque next_cash lin3e273_local.payable lin3e257_budget.betweenD lin3e258_forecast.forecast fullAt age.
Theorem paid_prefix h (D:nat->ldat) es s ss st t z Q r top :
 let ds:=D 0::row_tail h D in let low:=s::ss in let e:=D (S h) in
 let rows:=ds++e::es in let all:=low++st::t in let u:=cash (S h) D z Q r in
 length ss=h -> TowD rows -> fixedClass (D 0) -> TInv rows all ->
 Firstd (D 0) r (rsOf s) -> scheduled rows all z Q top ->
 uniform (S h) D -> sent (S h) D z Q r ->
 Firstd e u (rsOf st) /\ length (rsOf st)=amount (S h) D z Q r /\
 full_payment ds low r (dP e) u /\
 scheduled ds (reset_rows ds low r) z (Q+1) (last_reset h D z Q r).
Proof.
 revert D s ss z Q r. induction h as [|h IH];intros D s ss z Q r ds low e rows all u Len L K T R X G [B [Y [Due Send]]];
 destruct ss as [|a ss];try discriminate;
 destruct (G 0 (Nat.lt_0_succ _)) as [V F];
 pose proof (proj1 (proj2 L)) as Ch.
 - destruct (send_one (D 0) e es s st t z Q r top L K T R X V F B Due)
    as (Next & Pay & Eq & Out).
   split;[exact Next|]. split.
   + rewrite <-marker_brief. exact (proj2 (proj2 (proj1 (proj2 X)))).
   + pose proof (proj1 X) as A.
     destruct (full_form _ _ _ A B) as (rs & H & g & gf & ->).
     split;[exact (conj Pay (conj (proj1 Ch) (eq_sym Eq)))|].
     split;[exact (dated_reset _ _ _ _ _ _ _ _ A)|].
     split;[reflexivity|exact (eq_trans (empty_fields _ _ _ _) Out)].
 - injection Len as Len. set (D':=fun i=>D (S i)).
   destruct (send_one (D 0) (D 1) (row_tail h D'++e::es) s a (ss++st::t) z Q r top L K T R X V F B Due)
    as (Next & Pay & Eq & Out).
   destruct (IH D' a ss (over z) (age z Q) (next_cash (D 0) z Q r) Len
      (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T)) Next (proj2 X)
      (fun i H0=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H0)) Send) as (R' & M & P & S0).
   refine (conj R' (conj M _)).
   pose proof (proj1 X) as A.
   destruct (full_form _ _ _ A B) as (rs & H & g & gf & ->).
   change (full_payment (D' 0::row_tail h D') (a::ss) (next_cash (D 0) z Q r) (dP e) u) in P.
   rewrite <-Eq in P,S0.
   split;[exact (conj Pay P)|]. split;[exact (dated_reset _ _ _ _ _ _ _ _ A)|].
   rewrite (age_full z Q B Y). cbn [last_reset]. rewrite <-Eq. exact S0.
Qed.
