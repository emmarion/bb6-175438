From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_relay lin3e476_step lin3e525_relay lin3e529_join lin3e529_rows lin3e532_budget lin3e540_touch lin3e540_visit lin3e561_visit lin3e578_move lin3e582_flow lin3e582_step lin3e602_step lin3e606_debit lin3i14_e476_step lin3i14_e491_instances lin3i14_e602_drive lin3i14_e606_drive lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3i14_e476_step lin3i14_e491_instances lin3e525_relay lin3e532_budget lin3e540_touch lin3e582_step.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e539_limit.reward.
From L3 Require Import lin3i14_e602_drive lin3e227_relay lin3e529_join lin3e529_rows lin3e540_visit lin3e561_visit lin3e578_move lin3e582_flow lin3e525_relay.
Local Open Scope nat_scope.
Local Opaque balanceAt quote.
From L3 Require Import lin3e602_step lin3e606_debit lin3i14_e606_drive.
Theorem marked_visit n Fb bare u f Q a p z b e w c :
 let k:=level n in let i:=reserve_at bare u in
 roomAt n Q -> e+3<=i ->
 routeAt (upperP k) (atDate k Q) a p z b e w ->
 measured n Fb bare u f Q a p z c ->
 exists g dst,g<=f /\ g mod 4=f mod 4 /\ c -[tm]->+ dst /\ measured n Fb bare u g (S Q) b e w dst.
Proof.
 intros k i Room Credit V. destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|
    ds ss C x v p Scan Space].
 - intros (M & R & Eq & F).
   rewrite (same_request k Q) in A.
   destruct (lin3e578_move.free_up n Fb R Q z w c Room F A) as (s & Y & X).
   exists f,s. split;[lia|]. split;[reflexivity|]. split;[exact Y|]. split;[exact M|].
   exists R. exact (conj Eq X).
 - intros (Money & R & Store & F).
   pose proof (short_grows j p) as G.
   destruct (spend _ _ _ _ G Credit Money) as [Funds Next].
   rewrite (same_request k Q) in Stop |- *.
   destruct (path_stop _ _ _ _ _ _ _ _ _ D Stop F) as (mid & A & H).
   destruct (restore_all n Fb R Q a b p f (right_at bare u) mid Room Scale Store
     (right_finite bare u) Funds H) as (Paid & dst & T & B & Eq & Out).
   exists (Z.to_nat (Z.of_nat f-snd (quote a b (balanceAt k (20+8*Q) (3+2*Q)) p))),dst.
   split.
   + apply debit. exact (proj1 (proj2 Paid)).
   + split;[exact (back_mod _ _ _ _ _ Funds Paid)|]. split;[exact (progress_trans _ _ _ _ A B)|].
     split;[exact (credit_back _ _ _ _ _ _ _ G Money Paid)|].
     exists T. exact (conj Eq Out).
 - exact (marked_drive n Fb Q ds ss C x v c p bare u f Room Space Credit Scan).
Qed.
