From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win lin3e12_cls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition cz3 : cls := mkC 8%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 85; PW8 68; PK8; PW8 23; PS8; PW8 98; PW8 13; PK8; PW8 23; PS8; PW8 69; PW8 32; PW8 13; PK8; PW8 23; PS8; PW8 69; PW8 10; PK8; PW8 23; PS8; PW8 16; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 13%N; Kv S0 1%nat 4%N 16%N]) 588%N 0%nat.
Lemma cz3_ok : tabOK [cz3] = true. Proof. vm_compute. reflexivity. Qed.
Definition pz3 : rpd :=
  RP [2%nat] [0; 0; 1; 0; 1; 0; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 25 10
     [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat t1 [] [Kv S0 1 4 16].
Lemma cz3_rp : rpOf cz3 = Some pz3.
Proof. vm_compute. reflexivity. Qed.
Lemma cz3_bnd : cB cz3 = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cz3_law : RowLaw cz3 pz3.
Proof. exact (rowLaw [cz3] cz3 pz3 cz3_ok (or_introl eq_refl) cz3_rp). Qed.
Lemma cz3_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  exists t, (588 <= t)%nat /\
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> t /
  cfgR l (N.to_nat (c + 15)) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 12)) *> rr) /\
  forall i ci, (i <= t)%nat ->
    cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> i / ci ->
    ~ Dpat ci.
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cz3) e).
  { rewrite cz3_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cz3_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  exists t.
  cbn [pz3 pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R, D.
  unfold xv in R, D. cbn [ex e] in R, D.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R, D by lia.
  replace (N.to_nat (c + 25 - 10)) with (N.to_nat (c + 15)) in R by lia.
  replace (N.to_nat (x + 4 - 16)) with (N.to_nat (x - 12)) in R by lia.
  split; [|split; [exact R|exact D]].
  assert (EK : N.to_nat (cK cz3) = 588%nat) by (vm_compute; reflexivity). rewrite EK in Ht. exact Ht.
Qed.
