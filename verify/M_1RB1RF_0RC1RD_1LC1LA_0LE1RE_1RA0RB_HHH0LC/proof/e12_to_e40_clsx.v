(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc r6_to_r20_mtab.
From L3 Require lin3e9_unit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e12_cls.
Import Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win List
 Arith Lia NArith ZArith Bool ListNotations.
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
End lin3e12_cls.

Module lin3e12_unit2.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3r19_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3s7_cells
 lin3r13_psi lin3e9_unit lin3e12_cls.
Local Open Scope N_scope.
Definition wIn (u : list ps) : list ps := u ++ [pB; pD; pDp].
Definition wNF (u : list ps) : list ps := u ++ [pB; pD; pD].
Definition wOut (u : list ps) : list ps := u ++ [pC; pB; pB; pDp].
Lemma Tv_wIn u : Tv (wIn u) = Tv (wNF u).
Proof. unfold wIn, wNF. rewrite !Tv_app. reflexivity. Qed.
Lemma fzl_fz u v : NF u -> NF v -> fzl (u ++ v ++ [pDp]) = true.
Proof. intros Hu Hv. rewrite app_assoc. apply fzl_Dp. apply NF_app. split; assumption. Qed.
Lemma nfrz_fz u v : NF u -> NF v -> nfrz (u ++ v ++ [pDp]) = 1.
Proof. intros Hu Hv. rewrite app_assoc. apply nfrz_Dp. apply NF_app. split; assumption. Qed.
Definition RloN2 (P : nat) : N := 9 * N.of_nat P + 111.
Definition LandP2 (P : nat) (r : N) : Prop :=
  r mod 4 = 3 /\ RloN2 P <= r /\ (0 <= Y1 P r + 4)%Z /\ (Y1 P r + 4 < 2 * 4 ^ Z.of_nat (S P))%Z /\ (Y1 P r mod 4 = 0)%Z /\
  exists u, lowW (Z.to_N (Y1 P r + 4)) P = wNF u /\ okW (wIn u) /\ okW (wOut u).
End lin3e12_unit2.

Module lin3e17_cls.
Import Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win lin3e12_cls List
 Arith Lia NArith ZArith Bool ListNotations.
Definition cit : cls := mkC 12%nat 2%nat 1%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 12%N; Kc S0 2%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 10%N 4%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S1 6%N; Kc S0 1%N; Kc S1 12%N; Kc S0 2%N; Kc S1 6%N; Kv S0 1%nat 4%N 4%N]) 93%N 0%nat.
Lemma cit_ok : tabOK [cit] = true. Proof. vm_compute. reflexivity. Qed.
Definition pit : rpd := Eval vm_compute in match rpOf cit with Some p => p | None => RP [] [] tE [] 0 0 [] tE [] [] end.
Lemma cit_rp : rpOf cit = Some pit.
Proof. vm_compute. reflexivity. Qed.
Lemma cit_bnd : cB cit = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cit_law : RowLaw cit pit.
Proof. exact (rowLaw [cit] cit pit cit_ok (or_introl eq_refl) cit_rp). Qed.
Lemma cit_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0]%nat)) (tc tE *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 6)) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 2; 0]%nat)) (tc tE *> [S0]^^(N.to_nat x) *> rr).
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cit) e).
  { rewrite cit_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cit_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  cbn [pit pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R.
  unfold xv in R. cbn [ex e] in R.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R by lia.
  replace (N.to_nat (c + 10 - 4)) with (N.to_nat (c + 6)) in R by lia.
  replace (N.to_nat (x + 4 - 4)) with (N.to_nat x) in R by lia.
  apply multistep_evstep_iff. exists t. exact R.
Qed.
End lin3e17_cls.

Module lin3e40_clsx.
Import Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win
 lin3e12_cls List Arith Lia NArith ZArith Bool ListNotations.
Definition cxb : cls := mkC 3%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 67; PW8 68; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 2%N 10%N]) 292%N 0%nat.
Lemma cxb_ok : tabOK [cxb] = true. Proof. vm_compute. reflexivity. Qed.
Definition pxb : rpd :=
  RP [2%nat] [1; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 15 6
     [1; 1; 1; 1; 0]%nat t1 [] [Kv S0 1 2 10].
Lemma cxb_rp : rpOf cxb = Some pxb.
Proof. vm_compute. reflexivity. Qed.
Lemma cxb_bnd : cB cxb = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cxb_law : RowLaw cxb pxb.
Proof. exact (rowLaw [cxb] cxb pxb cxb_ok (or_introl eq_refl) cxb_rp). Qed.
Lemma cxb_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  exists t, (292 <= t)%nat /\
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> t /
  cfgR l (N.to_nat (c + 9)) (enc ([2%nat] ++ U ++ [1; 1; 1; 1; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 8)) *> rr) /\
  forall i ci, (i <= t)%nat ->
    cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> i / ci ->
    ~ Dpat ci.
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cxb) e).
  { rewrite cxb_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cxb_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  exists t.
  cbn [pxb pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R, D.
  unfold xv in R, D. cbn [ex e] in R, D.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R, D by lia.
  replace (N.to_nat (c + 15 - 6)) with (N.to_nat (c + 9)) in R by lia.
  replace (N.to_nat (x + 2 - 10)) with (N.to_nat (x - 8)) in R by lia.
  split; [|split; [exact R|exact D]].
  assert (EK : N.to_nat (cK cxb) = 292%nat) by (vm_compute; reflexivity). rewrite EK in Ht. exact Ht.
Qed.
Definition cxf : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 94; PW8 68; PK8; PW8 23; PS8; PW8 31; PK8; PW8 23; PS8; PW8 74; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 2%N 10%N]) 349%N 0%nat.
Lemma cxf_ok : tabOK [cxf] = true. Proof. vm_compute. reflexivity. Qed.
Definition pxf : rpd :=
  RP [2%nat] [0; 0; 2; 1; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 15 6
     [1; 1; 0; 1; 1; 1; 1; 0]%nat t1 [] [Kv S0 1 2 10].
Lemma cxf_rp : rpOf cxf = Some pxf.
Proof. vm_compute. reflexivity. Qed.
Lemma cxf_bnd : cB cxf = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cxf_law : RowLaw cxf pxf.
Proof. exact (rowLaw [cxf] cxf pxf cxf_ok (or_introl eq_refl) cxf_rp). Qed.
Lemma cxf_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  exists t, (349 <= t)%nat /\
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 2; 1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> t /
  cfgR l (N.to_nat (c + 9)) (enc ([2%nat] ++ U ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 8)) *> rr) /\
  forall i ci, (i <= t)%nat ->
    cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 2; 1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> i / ci ->
    ~ Dpat ci.
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cxf) e).
  { rewrite cxf_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cxf_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  exists t.
  cbn [pxf pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R, D.
  unfold xv in R, D. cbn [ex e] in R, D.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R, D by lia.
  replace (N.to_nat (c + 15 - 6)) with (N.to_nat (c + 9)) in R by lia.
  replace (N.to_nat (x + 2 - 10)) with (N.to_nat (x - 8)) in R by lia.
  split; [|split; [exact R|exact D]].
  assert (EK : N.to_nat (cK cxf) = 349%nat) by (vm_compute; reflexivity). rewrite EK in Ht. exact Ht.
Qed.
End lin3e40_clsx.
