From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Theorem win_row tab x p : tabOK tab = true -> In x tab -> rpOf x = Some p ->
  forall e l r U, wf8 (cB x) e -> eT e 0 = uToks U -> Forall (fun d => d <= 1) U ->
  exists t, N.to_nat (cK x) <= t /\
    cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> t /
    cfgR l (xv e 0 (pA p) (pDd p)) (enc (pTop p ++ U ++ pLd' p)) (tc (pTl' p) *> (pRc p *> semL8 e (pRO p) r)) /\
    forall i ci, i <= t ->
      cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> i / ci -> ~ Dpat ci.
Proof. exact (contact_T tab x p). Qed.
Definition RowLaw (x : cls) (p : rpd) : Prop :=
  forall e l r U, wf8 (cB x) e -> eT e 0 = uToks U -> Forall (fun d => d <= 1) U ->
  exists t, N.to_nat (cK x) <= t /\
    cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> t /
    cfgR l (xv e 0 (pA p) (pDd p)) (enc (pTop p ++ U ++ pLd' p)) (tc (pTl' p) *> (pRc p *> semL8 e (pRO p) r)) /\
    forall i ci, i <= t ->
      cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> i / ci -> ~ Dpat ci.
Theorem rowLaw tab x p : tabOK tab = true -> In x tab -> rpOf x = Some p -> RowLaw x p.
Proof. intros Ht Hin Hp e l r U. exact (win_row tab x p Ht Hin Hp e l r U). Qed.
