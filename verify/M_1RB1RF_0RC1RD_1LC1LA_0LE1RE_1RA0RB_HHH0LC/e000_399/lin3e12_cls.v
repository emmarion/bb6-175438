From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition cfz : cls := mkC 7%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 100; PW8 68; PK8; PW8 23; PS8; PW8 58; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 40; PK8; PW8 23; PS8; PW8 56; PW8 13; PK8; PW8 23; PS8; PW8 33; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 48; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 39; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 51; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 31; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 37; PK8; PW8 23; PS8; PW8 53; PW8 13; PK8; PW8 23; PS8; PW8 30; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 45; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 40; PK8; PW8 23; PS8; PW8 56; PW8 13; PK8; PW8 23; PS8; PW8 33; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 48; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 51; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 51; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 42; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 46; PK8; PW8 23; PS8; PW8 62; PW8 13; PK8; PW8 23; PS8; PW8 39; PW8 26; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 170%N 68%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 4%N 104%N]) 3149%N 0%nat.
Lemma cfz_ok : tabOK [cfz] = true. Proof. vm_compute. reflexivity. Qed.
Definition pfz : rpd :=
  RP [2%nat] [1; 1; 0; 1; 0; 2; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 170 68
     [0; 0; 1; 1; 1; 1; 0; 2; 0]%nat t1 [] [Kv S0 1 4 104].
Lemma cfz_rp : rpOf cfz = Some pfz.
Proof. vm_compute. reflexivity. Qed.
Lemma cfz_bnd : cB cfz = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cfz_law : RowLaw cfz pfz.
Proof. exact (rowLaw [cfz] cfz pfz cfz_ok (or_introl eq_refl) cfz_rp). Qed.
Lemma uToks_23' U : Forall (fun d => (d <= 1)%nat) U -> Forall (fun t => t = 2%N \/ t = 3%N) (uToks U).
Proof.
  intro H. unfold uToks. apply Forall_rev. apply Forall_map.
  eapply Forall_impl; [|exact H]. intros d Hd. cbv beta in Hd. destruct d as [|[|d]]; [left|right|lia]; reflexivity.
Qed.
Lemma cfz_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  exists t, (3149 <= t)%nat /\
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0; 1; 0; 2; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> t /
  cfgR l (N.to_nat (c + 102)) (enc ([2%nat] ++ U ++ [0; 0; 1; 1; 1; 1; 0; 2; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 100)) *> rr) /\
  forall i ci, (i <= t)%nat ->
    cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0; 1; 0; 2; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> i / ci ->
    ~ Dpat ci.
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cfz) e).
  { rewrite cfz_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cfz_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  exists t.
  cbn [pfz pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R, D.
  unfold xv in R, D. cbn [ex e] in R, D.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R, D by lia.
  replace (N.to_nat (c + 170 - 68)) with (N.to_nat (c + 102)) in R by lia.
  replace (N.to_nat (x + 4 - 104)) with (N.to_nat (x - 100)) in R by lia.
  split; [|split; [exact R|exact D]].
  assert (EK : N.to_nat (cK cfz) = 3149%nat) by (vm_compute; reflexivity). rewrite EK in Ht. exact Ht.
Qed.
