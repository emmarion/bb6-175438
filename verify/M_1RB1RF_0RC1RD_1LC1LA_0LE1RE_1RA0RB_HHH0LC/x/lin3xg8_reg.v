(* lin3xg8_reg (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xd8_reg.allR.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  70 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3e27_geo.
From L3 Require lin3e697_power.
From L3 Require lin3e83_law.
From L3 Require lin3ex1_branch.
From L3 Require lin3ex4_all.
From L3 Require lin3ex4_kid.
From L3 Require lin3ex4_pass.
From L3 Require lin3ex4_reg.
From L3 Require lin3ex4_wide.
From L3 Require lin3i04_start.
From L3 Require lin3w08_pow.
From L3 Require lin3w11_mass.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_w12_level.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3w54_wfast.
From L3 Require lin3x54_level.
From L3 Require lin3x65_level.
From L3 Require lin3x92_level.
From L3 Require lin3xd7_reg.
From L3 Require lin3xd8_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_kid.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_y03_num_powD2 := ltac:(let b:=eval cbv delta [lin3y03_num.powD2] in lin3y03_num.powD2 in let b:=eval pattern lin3w48_pow.mulD in b in match b with ?G _ => let r:=eval cbv beta in (G mulDq) in exact r end).
Lemma q_y03_num_powD2_ok (k : nat) (a : BinNums.Z) : q_y03_num_powD2 k a=lin3y03_num.powD2 k a.
Proof. unfold q_y03_num_powD2,lin3y03_num.powD2. cbv zeta. eqs ltac:(rewrite ?mulDq_ok). Qed.
Definition q_y03_num_leT := ltac:(let b:=eval cbv delta [lin3y03_num.leT] in lin3y03_num.leT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3y03_num.powD2 in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_y03_num_powD2) in exact r end).
Lemma q_y03_num_leT_ok (k : nat) (Q c a : BinNums.Z) : q_y03_num_leT k Q c a=lin3y03_num.leT k Q c a.
Proof. unfold q_y03_num_leT,lin3y03_num.leT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?q_y03_num_powD2_ok). Qed.
Definition q_y03_num_ltT := ltac:(let b:=eval cbv delta [lin3y03_num.ltT] in lin3y03_num.ltT in let b:=eval pattern lin3y03_num.leT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_leT) in exact r end).
Lemma q_y03_num_ltT_ok (k : nat) (Q c a : BinNums.Z) : q_y03_num_ltT k Q c a=lin3y03_num.ltT k Q c a.
Proof. unfold q_y03_num_ltT,lin3y03_num.ltT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok). Qed.
Definition q_y03_num_powU2 := ltac:(let b:=eval cbv delta [lin3y03_num.powU2] in lin3y03_num.powU2 in let b:=eval pattern lin3w48_pow.mulU in b in match b with ?G _ => let r:=eval cbv beta in (G mulUq) in exact r end).
Lemma q_y03_num_powU2_ok (k : nat) (a : BinNums.Z) : q_y03_num_powU2 k a=lin3y03_num.powU2 k a.
Proof. unfold q_y03_num_powU2,lin3y03_num.powU2. cbv zeta. eqs ltac:(rewrite ?mulUq_ok). Qed.
Definition q_y03_num_geT := ltac:(let b:=eval cbv delta [lin3y03_num.geT] in lin3y03_num.geT in let b:=eval pattern lin3y03_num.powU2,lin3w48_pow.mulD,lin3w48_c_w11_tests.zpD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_powU2 mulDq zpDq) in exact r end).
Lemma q_y03_num_geT_ok (k : nat) (Q c a : BinNums.Z) : q_y03_num_geT k Q c a=lin3y03_num.geT k Q c a.
Proof. unfold q_y03_num_geT,lin3y03_num.geT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_powU2_ok,?mulDq_ok,?zpDq_ok). Qed.
Definition q_y03_num_gtT := ltac:(let b:=eval cbv delta [lin3y03_num.gtT] in lin3y03_num.gtT in let b:=eval pattern lin3y03_num.geT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_geT) in exact r end).
Lemma q_y03_num_gtT_ok (k : nat) (Q c a : BinNums.Z) : q_y03_num_gtT k Q c a=lin3y03_num.gtT k Q c a.
Proof. unfold q_y03_num_gtT,lin3y03_num.gtT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_geT_ok). Qed.
Definition q_y03_num_stopT := ltac:(let b:=eval cbv delta [lin3y03_num.stopT] in lin3y03_num.stopT in let b:=eval pattern lin3y03_num.ltT,lin3y03_num.geT,lin3y03_num.leT,lin3y03_num.gtT in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_ltT q_y03_num_geT q_y03_num_leT q_y03_num_gtT) in exact r end).
Lemma q_y03_num_stopT_ok (k : nat) (s : lin3y03_num.stopKind) (Q : BinNums.Z) : q_y03_num_stopT k s Q=lin3y03_num.stopT k s Q.
Proof. unfold q_y03_num_stopT,lin3y03_num.stopT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_ltT_ok,?q_y03_num_geT_ok,?q_y03_num_leT_ok,?q_y03_num_gtT_ok). Qed.
Definition q_y03_num_pairU := ltac:(let b:=eval cbv delta [lin3y03_num.pairU] in lin3y03_num.pairU in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulUq zpUq) in exact r end).
Lemma q_y03_num_pairU_ok (e c : BinNums.Z) : q_y03_num_pairU e c=lin3y03_num.pairU e c.
Proof. unfold q_y03_num_pairU,lin3y03_num.pairU. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok). Qed.
Definition q_y03_num_limitP := ltac:(let b:=eval cbv delta [lin3y03_num.limitP] in lin3y03_num.limitP in let b:=eval pattern lin3y03_num.pairU,lin3y03_num.powD2 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_pairU q_y03_num_powD2) in exact r end).
Lemma q_y03_num_limitP_ok (k : nat) (C : BinNums.Z) : q_y03_num_limitP k C=lin3y03_num.limitP k C.
Proof. unfold q_y03_num_limitP,lin3y03_num.limitP. cbv zeta. eqs ltac:(rewrite ?q_y03_num_pairU_ok,?q_y03_num_powD2_ok). Qed.
Definition q_y03_num_pairD := ltac:(let b:=eval cbv delta [lin3y03_num.pairD] in lin3y03_num.pairD in let b:=eval pattern lin3w48_pow.mulD,lin3w48_c_w11_tests.zpD in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulDq zpDq) in exact r end).
Lemma q_y03_num_pairD_ok (e c : BinNums.Z) : q_y03_num_pairD e c=lin3y03_num.pairD e c.
Proof. unfold q_y03_num_pairD,lin3y03_num.pairD. cbv zeta. eqs ltac:(rewrite ?mulDq_ok,?zpDq_ok). Qed.
Definition q_y03_num_aboveP := ltac:(let b:=eval cbv delta [lin3y03_num.aboveP] in lin3y03_num.aboveP in let b:=eval pattern lin3y03_num.powU2,lin3y03_num.pairD in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_powU2 q_y03_num_pairD) in exact r end).
Lemma q_y03_num_aboveP_ok (k : nat) (C L c m : BinNums.Z) : q_y03_num_aboveP k C L c m=lin3y03_num.aboveP k C L c m.
Proof. unfold q_y03_num_aboveP,lin3y03_num.aboveP. cbv zeta. eqs ltac:(rewrite ?q_y03_num_powU2_ok,?q_y03_num_pairD_ok). Qed.
Definition q_y03_num_underP := ltac:(let b:=eval cbv delta [lin3y03_num.underP] in lin3y03_num.underP in let b:=eval pattern lin3y03_num.pairU,lin3y03_num.powD2 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_pairU q_y03_num_powD2) in exact r end).
Lemma q_y03_num_underP_ok (k : nat) (C L f : BinNums.Z) : q_y03_num_underP k C L f=lin3y03_num.underP k C L f.
Proof. unfold q_y03_num_underP,lin3y03_num.underP. cbv zeta. eqs ltac:(rewrite ?q_y03_num_pairU_ok,?q_y03_num_powD2_ok). Qed.
Definition q_y03_num_classT := ltac:(let b:=eval cbv delta [lin3y03_num.classT] in lin3y03_num.classT in let b:=eval pattern lin3y03_num.aboveP,lin3y03_num.underP in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_aboveP q_y03_num_underP) in exact r end).
Lemma q_y03_num_classT_ok (k : nat) (r : lin3y03_num.rootKind) (C : BinNums.Z) : q_y03_num_classT k r C=lin3y03_num.classT k r C.
Proof. unfold q_y03_num_classT,lin3y03_num.classT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_aboveP_ok,?q_y03_num_underP_ok). Qed.
Definition q_y03_num_rootT := ltac:(let b:=eval cbv delta [lin3y03_num.rootT] in lin3y03_num.rootT in let b:=eval pattern lin3y03_num.limitP,lin3y03_num.aboveP,lin3y03_num.classT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_limitP q_y03_num_aboveP q_y03_num_classT) in exact r end).
Lemma q_y03_num_rootT_ok (k : nat) (r : lin3y03_num.rootKind) (C : BinNums.Z) : q_y03_num_rootT k r C=lin3y03_num.rootT k r C.
Proof. unfold q_y03_num_rootT,lin3y03_num.rootT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_limitP_ok,?q_y03_num_aboveP_ok,?q_y03_num_classT_ok). Qed.
Definition q_w48_fast_entOf := ltac:(let b:=eval cbv delta [lin3w48_fast.entOf] in lin3w48_fast.entOf in let b:=eval pattern lin3w48_pow.mulD,lin3w48_pow.mulU in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulDq mulUq) in exact r end).
Lemma q_w48_fast_entOf_ok (j : nat) (X : BinNums.Z) (lu ld ku kl : lin3w08_pow.fl) : q_w48_fast_entOf j X lu ld ku kl=lin3w48_fast.entOf j X lu ld ku kl.
Proof. unfold q_w48_fast_entOf,lin3w48_fast.entOf. cbv zeta. eqs ltac:(rewrite ?mulDq_ok,?mulUq_ok). Qed.
Definition q_w48_fast_stepU := stepUq.
Lemma q_w48_fast_stepU_ok f : q_w48_fast_stepU f=lin3w48_fast.stepU f. Proof. apply stepUq_ok. Qed.
Fixpoint q_w48_fast_tabs (X:Z) (n j:nat) (lu ld ku kl:lin3w08_pow.fl) : list lin3w48_fast.ent := match n with O => nil | S n' => q_w48_fast_entOf j X lu ld ku kl::
  (let lu':=q_w48_fast_stepU lu in let ld':=nextDq ld in q_w48_fast_tabs X n' (S j) lu' ld' (mulUq (mulUq (1,34) (powUq lu 15)) ku) (mulDq (mulDq (1022,24) (powDq ld 15)) kl)) end.
Lemma q_w48_fast_tabs_ok X n : forall j lu ld ku kl,q_w48_fast_tabs X n j lu ld ku kl=lin3w48_fast.tabs X n j lu ld ku kl.
Proof. induction n as [|n IH];intros j lu ld ku kl;[reflexivity|]. cbn [q_w48_fast_tabs lin3w48_fast.tabs]. cbv zeta. rewrite IH,q_w48_fast_entOf_ok,q_w48_fast_stepU_ok,nextDq_ok,!mulUq_ok,!mulDq_ok,powUq_ok,powDq_ok. reflexivity. Qed.
Fixpoint q_w48_c_w11_tests_lxU (i:nat) : lin3w08_pow.fl := match i with O => lin3w48_pow.upN (lin3e27_geo.lam2,0) | S j => stepUq (q_w48_c_w11_tests_lxU j) end.
Lemma q_w48_c_w11_tests_lxU_ok i : q_w48_c_w11_tests_lxU i=lin3w48_c_w11_tests.lxU i. Proof. induction i as [|i IH];[reflexivity|]. cbn [q_w48_c_w11_tests_lxU lin3w48_c_w11_tests.lxU]. rewrite stepUq_ok,IH. reflexivity. Qed.
Fixpoint q_w48_pow_lamD (i:nat) : lin3w08_pow.fl := match i with O => lin3w48_pow.dnN (lin3e27_geo.lam2,0) | S j => nextDq (q_w48_pow_lamD j) end.
Lemma q_w48_pow_lamD_ok i : q_w48_pow_lamD i=lin3w48_pow.lamD i. Proof. induction i as [|i IH];[reflexivity|]. cbn [q_w48_pow_lamD lin3w48_pow.lamD]. rewrite nextDq_ok,IH. reflexivity. Qed.
Fixpoint q_w48_c_w11_tests_kU (k j:nat) : lin3w08_pow.fl := match j with O => lin3w48_pow.upN (lin3w11_mass.KU k 0,0) | S i => mulUq (mulUq (1,34) (powUq (q_w48_c_w11_tests_lxU (S i)) 15)) (q_w48_c_w11_tests_kU k i) end.
Lemma q_w48_c_w11_tests_kU_ok k j : q_w48_c_w11_tests_kU k j=lin3w48_c_w11_tests.kU k j. Proof. induction j as [|j IH];[reflexivity|]. cbn [q_w48_c_w11_tests_kU lin3w48_c_w11_tests.kU]. rewrite !mulUq_ok,powUq_ok,q_w48_c_w11_tests_lxU_ok,IH. reflexivity. Qed.
Fixpoint q_w48_c_w11_tests_kL (k j:nat) : lin3w08_pow.fl := match j with O => lin3w48_pow.dnN (lin3w11_mass.KL k 0,0) | S i => mulDq (mulDq (1022,24) (powDq (q_w48_pow_lamD (S i)) 15)) (q_w48_c_w11_tests_kL k i) end.
Lemma q_w48_c_w11_tests_kL_ok k j : q_w48_c_w11_tests_kL k j=lin3w48_c_w11_tests.kL k j. Proof. induction j as [|j IH];[reflexivity|]. cbn [q_w48_c_w11_tests_kL lin3w48_c_w11_tests.kL]. rewrite !mulDq_ok,powDq_ok,q_w48_pow_lamD_ok,IH. reflexivity. Qed.
Definition q_w48_fast_table := ltac:(let b:=eval cbv delta [lin3w48_fast.table] in lin3w48_fast.table in let b:=eval pattern lin3w48_fast.tabs,lin3w48_c_w11_tests.lxU,lin3w48_pow.lamD,lin3w48_c_w11_tests.kU,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_tabs q_w48_c_w11_tests_lxU q_w48_pow_lamD q_w48_c_w11_tests_kU q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_fast_table_ok (k : nat) (X : BinNums.Z) (n : nat) : q_w48_fast_table k X n=lin3w48_fast.table k X n.
Proof. unfold q_w48_fast_table,lin3w48_fast.table. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_tabs_ok,?q_w48_c_w11_tests_lxU_ok,?q_w48_pow_lamD_ok,?q_w48_c_w11_tests_kU_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_fast_gUe := ltac:(let b:=eval cbv delta [lin3w48_fast.gUe] in lin3w48_fast.gUe in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulUq zpUq) in exact r end).
Lemma q_w48_fast_gUe_ok (e : lin3w48_fast.ent) (U I : BinNums.Z) : q_w48_fast_gUe e U I=lin3w48_fast.gUe e U I.
Proof. unfold q_w48_fast_gUe,lin3w48_fast.gUe. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok). Qed.
Definition q_w48_fast_safeE := ltac:(let b:=eval cbv delta [lin3w48_fast.safeE] in lin3w48_fast.safeE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_fast.gUe,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_w48_fast_safeE_ok (e : lin3w48_fast.ent) (H X : BinNums.Z) : q_w48_fast_safeE e H X=lin3w48_fast.safeE e H X.
Proof. unfold q_w48_fast_safeE,lin3w48_fast.safeE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_fast_gUe_ok,?mulDq_ok). Qed.
Definition q_w48_fast_gDe := ltac:(let b:=eval cbv delta [lin3w48_fast.gDe] in lin3w48_fast.gDe in let b:=eval pattern lin3w48_pow.mulD,lin3w48_c_w11_tests.zpD in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulDq zpDq) in exact r end).
Lemma q_w48_fast_gDe_ok (e : lin3w48_fast.ent) (U I : BinNums.Z) : q_w48_fast_gDe e U I=lin3w48_fast.gDe e U I.
Proof. unfold q_w48_fast_gDe,lin3w48_fast.gDe. cbv zeta. eqs ltac:(rewrite ?mulDq_ok,?zpDq_ok). Qed.
Definition q_w48_fast_highE := ltac:(let b:=eval cbv delta [lin3w48_fast.highE] in lin3w48_fast.highE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_w48_fast_highE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_fast_highE e U I X=lin3w48_fast.highE e U I X.
Proof. unfold q_w48_fast_highE,lin3w48_fast.highE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?mulDq_ok,?q_w48_fast_gDe_ok). Qed.
Definition q_w48_fast_zeroE := ltac:(let b:=eval cbv delta [lin3w48_fast.zeroE] in lin3w48_fast.zeroE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq mulDq) in exact r end).
Lemma q_w48_fast_zeroE_ok (e : lin3w48_fast.ent) (U X : BinNums.Z) : q_w48_fast_zeroE e U X=lin3w48_fast.zeroE e U X.
Proof. unfold q_w48_fast_zeroE,lin3w48_fast.zeroE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?mulDq_ok). Qed.
(* the two high tests of a row share the leading part of their two ladders *)
Definition q_w48_fast_cutE (e:lin3w48_fast.ent) (U M X:Z) : bool :=
 if (if (if 9<=?U then U<?M else false) then q_w48_fast_safeE e (U-1) X else false) then
  (let hm:=shareD (lin3w48_fast.eMD e) (U/2) in let hl:=shareD (lin3w48_fast.eLD e) (U-U/2) in
   let hi:=fun I => if 0<=?X then lin3w48_fast.leZ (mulUq (1,4) (lin3w48_fast.eTU e)) (mulDq (mulDq (hm I) (hl (U-I))) (lin3w48_fast.eKL e)) else false in
   if (if hi (U/2) then hi (U/2-2) else false) then q_w48_fast_zeroE e (M-1) X else false) else false.
Lemma q_w48_fast_cutE_ok e U M X : q_w48_fast_cutE e U M X=lin3w48_fast.cutE e U M X.
Proof.
 unfold q_w48_fast_cutE,lin3w48_fast.cutE,lin3w48_fast.highE,lin3w48_fast.gDe. cbv zeta beta. rewrite q_w48_fast_safeE_ok,q_w48_fast_zeroE_ok,!mulUq_ok,!mulDq_ok,!shareD_ok.
 destruct (9<=?U),(U<?M),(lin3w48_fast.safeE e (U-1) X);reflexivity.
Qed.
Definition q_w48_fast_direct := ltac:(let b:=eval cbv delta [lin3w48_fast.direct] in lin3w48_fast.direct in let b:=eval pattern lin3w48_fast.entOf,lin3w48_c_w11_tests.lxU,lin3w48_pow.lamD,lin3w48_c_w11_tests.kU,lin3w48_c_w11_tests.kL in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_entOf q_w48_c_w11_tests_lxU q_w48_pow_lamD q_w48_c_w11_tests_kU q_w48_c_w11_tests_kL) in exact r end).
Lemma q_w48_fast_direct_ok (k : nat) (X : BinNums.Z) (j : nat) : q_w48_fast_direct k X j=lin3w48_fast.direct k X j.
Proof. unfold q_w48_fast_direct,lin3w48_fast.direct. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_entOf_ok,?q_w48_c_w11_tests_lxU_ok,?q_w48_pow_lamD_ok,?q_w48_c_w11_tests_kU_ok,?q_w48_c_w11_tests_kL_ok). Qed.
Definition q_w48_fast_getE := ltac:(let b:=eval cbv delta [lin3w48_fast.getE] in lin3w48_fast.getE in let b:=eval pattern lin3w48_fast.direct in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_fast_direct) in exact r end).
Lemma q_w48_fast_getE_ok (k : nat) (X : BinNums.Z) (tb : list lin3w48_fast.ent) (j : nat) : q_w48_fast_getE k X tb j=lin3w48_fast.getE k X tb j.
Proof. unfold q_w48_fast_getE,lin3w48_fast.getE. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_direct_ok). Qed.
Definition q_w48_fast_aboveE := ltac:(let b:=eval cbv delta [lin3w48_fast.aboveE] in lin3w48_fast.aboveE in let b:=eval pattern lin3w48_fast.getE,lin3w48_fast.cutE,lin3w48_fast.safeE in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_getE q_w48_fast_cutE q_w48_fast_safeE) in exact r end).
Lemma q_w48_fast_aboveE_ok (k : nat) (X : BinNums.Z) (tb : list lin3w48_fast.ent) (U4 : BinNums.Z) (us : list BinNums.Z) (i : nat) : q_w48_fast_aboveE k X tb U4 us i=lin3w48_fast.aboveE k X tb U4 us i.
Proof. unfold q_w48_fast_aboveE,lin3w48_fast.aboveE. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_getE_ok,?q_w48_fast_cutE_ok,?q_w48_fast_safeE_ok). Qed.
Definition q_w48_fast_upF := ltac:(let b:=eval cbv delta [lin3w48_fast.upF] in lin3w48_fast.upF in let b:=eval pattern lin3w48_fast.aboveE in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_fast_aboveE) in exact r end).
Lemma q_w48_fast_upF_ok (k : nat) (X : BinNums.Z) (tb : list lin3w48_fast.ent) (z : nat) (U4 : BinNums.Z) (us : list BinNums.Z) : q_w48_fast_upF k X tb z U4 us=lin3w48_fast.upF k X tb z U4 us.
Proof. unfold q_w48_fast_upF,lin3w48_fast.upF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_aboveE_ok). Qed.
Definition q_w48_fast_levelF := ltac:(let b:=eval cbv delta [lin3w48_fast.levelF] in lin3w48_fast.levelF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.cutE,lin3w48_fast.getE,lin3w48_fast.upF in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_cutE q_w48_fast_getE q_w48_fast_upF) in exact r end).
Lemma q_w48_fast_levelF_ok (k z : nat) (X F U2 U3 U4 : BinNums.Z) (us : list BinNums.Z) : q_w48_fast_levelF k z X F U2 U3 U4 us=lin3w48_fast.levelF k z X F U2 U3 U4 us.
Proof. unfold q_w48_fast_levelF,lin3w48_fast.levelF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_cutE_ok,?q_w48_fast_getE_ok,?q_w48_fast_upF_ok). Qed.
Definition q_w48_fast_tollE := ltac:(let b:=eval cbv delta [lin3w48_fast.tollE] in lin3w48_fast.tollE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_w48_fast_tollE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_fast_tollE e U I X=lin3w48_fast.tollE e U I X.
Proof. unfold q_w48_fast_tollE,lin3w48_fast.tollE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?mulDq_ok,?q_w48_fast_gDe_ok). Qed.
Definition q_y03_level_paidF := ltac:(let b:=eval cbv delta [lin3y03_level.paidF] in lin3y03_level.paidF in let b:=eval pattern lin3w48_fast.direct,lin3w48_fast.safeE,lin3w48_fast.tollE,lin3w48_fast.zeroE in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_direct q_w48_fast_safeE q_w48_fast_tollE q_w48_fast_zeroE) in exact r end).
Lemma q_y03_level_paidF_ok (k : nat) (X F U2 : BinNums.Z) : q_y03_level_paidF k X F U2=lin3y03_level.paidF k X F U2.
Proof. unfold q_y03_level_paidF,lin3y03_level.paidF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_direct_ok,?q_w48_fast_safeE_ok,?q_w48_fast_tollE_ok,?q_w48_fast_zeroE_ok). Qed.
Definition q_w48_fast_restF := ltac:(let b:=eval cbv delta [lin3w48_fast.restF] in lin3w48_fast.restF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.cutE,lin3w48_fast.getE,lin3w48_fast.upF in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_cutE q_w48_fast_getE q_w48_fast_upF) in exact r end).
Lemma q_w48_fast_restF_ok (k z : nat) (X U2 U3 U4 : BinNums.Z) (us : list BinNums.Z) : q_w48_fast_restF k z X U2 U3 U4 us=lin3w48_fast.restF k z X U2 U3 U4 us.
Proof. unfold q_w48_fast_restF,lin3w48_fast.restF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_cutE_ok,?q_w48_fast_getE_ok,?q_w48_fast_upF_ok). Qed.
Definition q_w48_fast_over3E := ltac:(let b:=eval cbv delta [lin3w48_fast.over3E] in lin3w48_fast.over3E in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_w48_fast_over3E_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_fast_over3E e U I X=lin3w48_fast.over3E e U I X.
Proof. unfold q_w48_fast_over3E,lin3w48_fast.over3E. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?mulDq_ok,?q_w48_fast_gDe_ok). Qed.
Definition q_w48_fast_underE := ltac:(let b:=eval cbv delta [lin3w48_fast.underE] in lin3w48_fast.underE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_fast.gUe,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_w48_fast_underE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_fast_underE e U I X=lin3w48_fast.underE e U I X.
Proof. unfold q_w48_fast_underE,lin3w48_fast.underE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_fast_gUe_ok,?mulDq_ok). Qed.
Definition q_y03_level_oddF := ltac:(let b:=eval cbv delta [lin3y03_level.oddF] in lin3y03_level.oddF in let b:=eval pattern lin3w48_fast.direct,lin3w48_fast.safeE,lin3w48_fast.over3E,lin3w48_fast.underE,lin3w48_fast.highE,lin3w48_fast.zeroE in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_direct q_w48_fast_safeE q_w48_fast_over3E q_w48_fast_underE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_y03_level_oddF_ok (k : nat) (X F U2 : BinNums.Z) : q_y03_level_oddF k X F U2=lin3y03_level.oddF k X F U2.
Proof. unfold q_y03_level_oddF,lin3y03_level.oddF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_direct_ok,?q_w48_fast_safeE_ok,?q_w48_fast_over3E_ok,?q_w48_fast_underE_ok,?q_w48_fast_highE_ok,?q_w48_fast_zeroE_ok). Qed.
Definition q_w48_fast_overE := ltac:(let b:=eval cbv delta [lin3w48_fast.overE] in lin3w48_fast.overE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_w48_fast_overE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_w48_fast_overE e U I X=lin3w48_fast.overE e U I X.
Proof. unfold q_w48_fast_overE,lin3w48_fast.overE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?mulDq_ok,?q_w48_fast_gDe_ok). Qed.
Definition q_y03_level_lowF := ltac:(let b:=eval cbv delta [lin3y03_level.lowF] in lin3y03_level.lowF in let b:=eval pattern lin3w48_fast.direct,lin3w48_fast.safeE,lin3w48_fast.overE,lin3w48_fast.underE,lin3w48_fast.highE,lin3w48_fast.zeroE in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_direct q_w48_fast_safeE q_w48_fast_overE q_w48_fast_underE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_y03_level_lowF_ok (k : nat) (X F U2 : BinNums.Z) : q_y03_level_lowF k X F U2=lin3y03_level.lowF k X F U2.
Proof. unfold q_y03_level_lowF,lin3y03_level.lowF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_direct_ok,?q_w48_fast_safeE_ok,?q_w48_fast_overE_ok,?q_w48_fast_underE_ok,?q_w48_fast_highE_ok,?q_w48_fast_zeroE_ok). Qed.
Definition q_w54_wfast_evenRowE := ltac:(let b:=eval cbv delta [lin3w54_wfast.evenRowE] in lin3w54_wfast.evenRowE in let b:=eval pattern lin3w48_fast.safeE,lin3w48_fast.over3E,lin3w48_fast.underE,lin3w48_fast.highE,lin3w48_fast.zeroE in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_safeE q_w48_fast_over3E q_w48_fast_underE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_w54_wfast_evenRowE_ok (k : nat) (e : lin3w48_fast.ent) (U M X : BinNums.Z) : q_w54_wfast_evenRowE k e U M X=lin3w54_wfast.evenRowE k e U M X.
Proof. unfold q_w54_wfast_evenRowE,lin3w54_wfast.evenRowE. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_safeE_ok,?q_w48_fast_over3E_ok,?q_w48_fast_underE_ok,?q_w48_fast_highE_ok,?q_w48_fast_zeroE_ok). Qed.
Definition q_w54_wfast_levelEF := ltac:(let b:=eval cbv delta [lin3w54_wfast.levelEF] in lin3w54_wfast.levelEF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.cutE,lin3w48_fast.getE,lin3w54_wfast.evenRowE,lin3w48_fast.upF in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_cutE q_w48_fast_getE q_w54_wfast_evenRowE q_w48_fast_upF) in exact r end).
Lemma q_w54_wfast_levelEF_ok (k z : nat) (X F U2 U3 U4 : BinNums.Z) (us : list BinNums.Z) : q_w54_wfast_levelEF k z X F U2 U3 U4 us=lin3w54_wfast.levelEF k z X F U2 U3 U4 us.
Proof. unfold q_w54_wfast_levelEF,lin3w54_wfast.levelEF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_cutE_ok,?q_w48_fast_getE_ok,?q_w54_wfast_evenRowE_ok,?q_w48_fast_upF_ok). Qed.
Definition q_w48_fast_oddRowE := ltac:(let b:=eval cbv delta [lin3w48_fast.oddRowE] in lin3w48_fast.oddRowE in let b:=eval pattern lin3w48_fast.safeE,lin3w48_fast.over3E,lin3w48_fast.underE,lin3w48_fast.highE,lin3w48_fast.zeroE in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_safeE q_w48_fast_over3E q_w48_fast_underE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_w48_fast_oddRowE_ok (k : nat) (e : lin3w48_fast.ent) (U M X : BinNums.Z) : q_w48_fast_oddRowE k e U M X=lin3w48_fast.oddRowE k e U M X.
Proof. unfold q_w48_fast_oddRowE,lin3w48_fast.oddRowE. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_safeE_ok,?q_w48_fast_over3E_ok,?q_w48_fast_underE_ok,?q_w48_fast_highE_ok,?q_w48_fast_zeroE_ok). Qed.
Definition q_w48_fast_restUF := ltac:(let b:=eval cbv delta [lin3w48_fast.restUF] in lin3w48_fast.restUF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.oddRowE,lin3w48_fast.getE,lin3w48_fast.cutE,lin3w48_fast.upF in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_oddRowE q_w48_fast_getE q_w48_fast_cutE q_w48_fast_upF) in exact r end).
Lemma q_w48_fast_restUF_ok (k z : nat) (X U2 U3 U4 : BinNums.Z) (us : list BinNums.Z) : q_w48_fast_restUF k z X U2 U3 U4 us=lin3w48_fast.restUF k z X U2 U3 U4 us.
Proof. unfold q_w48_fast_restUF,lin3w48_fast.restUF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_oddRowE_ok,?q_w48_fast_getE_ok,?q_w48_fast_cutE_ok,?q_w48_fast_upF_ok). Qed.
Definition q_y03_level_rowsT := ltac:(let b:=eval cbv delta [lin3y03_level.rowsT] in lin3y03_level.rowsT in let b:=eval pattern lin3w48_fast.levelF,lin3y03_level.paidF,lin3w48_fast.restF,lin3y03_level.oddF,lin3y03_level.lowF,lin3w54_wfast.levelEF,lin3w48_fast.cutE,lin3w48_fast.direct,lin3w48_fast.restUF in b in match b with ?G _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_levelF q_y03_level_paidF q_w48_fast_restF q_y03_level_oddF q_y03_level_lowF q_w54_wfast_levelEF q_w48_fast_cutE q_w48_fast_direct q_w48_fast_restUF) in exact r end).
Lemma q_y03_level_rowsT_ok (k z : nat) (r : lin3y03_level.RegLevel) : q_y03_level_rowsT k z r=lin3y03_level.rowsT k z r.
Proof. unfold q_y03_level_rowsT,lin3y03_level.rowsT. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_levelF_ok,?q_y03_level_paidF_ok,?q_w48_fast_restF_ok,?q_y03_level_oddF_ok,?q_y03_level_lowF_ok,?q_w54_wfast_levelEF_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok,?q_w48_fast_restUF_ok). Qed.
Definition q_y03_level_commonT := ltac:(let b:=eval cbv delta [lin3y03_level.commonT] in lin3y03_level.commonT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3y03_level.rowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_y03_level_rowsT) in exact r end).
Lemma q_y03_level_commonT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_y03_level_commonT n0 z r=lin3y03_level.commonT n0 z r.
Proof. unfold q_y03_level_commonT,lin3y03_level.commonT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?q_y03_level_rowsT_ok). Qed.
Definition q_y03_gap_ogapT := ltac:(let b:=eval cbv delta [lin3y03_gap.ogapT] in lin3y03_gap.ogapT in let b:=eval pattern lin3y03_num.powU2,lin3y03_num.pairD in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_powU2 q_y03_num_pairD) in exact r end).
Lemma q_y03_gap_ogapT_ok (k : nat) (C : BinNums.Z) : q_y03_gap_ogapT k C=lin3y03_gap.ogapT k C.
Proof. unfold q_y03_gap_ogapT,lin3y03_gap.ogapT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_powU2_ok,?q_y03_num_pairD_ok). Qed.
Definition q_y03_gap_liftT := ltac:(let b:=eval cbv delta [lin3y03_gap.liftT] in lin3y03_gap.liftT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3y03_num.powD2 in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_y03_num_powD2) in exact r end).
Lemma q_y03_gap_liftT_ok (k : nat) (Q : BinNums.Z) : q_y03_gap_liftT k Q=lin3y03_gap.liftT k Q.
Proof. unfold q_y03_gap_liftT,lin3y03_gap.liftT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?q_y03_num_powD2_ok). Qed.
Definition q_ex4_wide_kidW := ltac:(let b:=eval cbv delta [lin3ex4_wide.kidW] in lin3ex4_wide.kidW in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3y03_gap.liftT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT q_y03_gap_liftT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_ex4_wide_kidW_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex4_wide_kidW n0 z r=lin3ex4_wide.kidW n0 z r.
Proof. unfold q_ex4_wide_kidW,lin3ex4_wide.kidW. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_y03_gap_liftT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition q_y03_gap_gapT := ltac:(let b:=eval cbv delta [lin3y03_gap.gapT] in lin3y03_gap.gapT in let b:=eval pattern lin3y03_num.powU2,lin3y03_num.pairD in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_powU2 q_y03_num_pairD) in exact r end).
Lemma q_y03_gap_gapT_ok (k : nat) (C : BinNums.Z) : q_y03_gap_gapT k C=lin3y03_gap.gapT k C.
Proof. unfold q_y03_gap_gapT,lin3y03_gap.gapT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_powU2_ok,?q_y03_num_pairD_ok). Qed.
Definition q_ex4_kid_kidX := ltac:(let b:=eval cbv delta [lin3ex4_kid.kidX] in lin3ex4_kid.kidX in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT,lin3y03_gap.liftT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_gapT q_y03_gap_liftT) in exact r end).
Lemma q_ex4_kid_kidX_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex4_kid_kidX n0 z r=lin3ex4_kid.kidX n0 z r.
Proof. unfold q_ex4_kid_kidX,lin3ex4_kid.kidX. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_gapT_ok,?q_y03_gap_liftT_ok). Qed.
Definition q_ex4_kid_kidY := ltac:(let b:=eval cbv delta [lin3ex4_kid.kidY] in lin3ex4_kid.kidY in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_gapT) in exact r end).
Lemma q_ex4_kid_kidY_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex4_kid_kidY n0 z r=lin3ex4_kid.kidY n0 z r.
Proof. unfold q_ex4_kid_kidY,lin3ex4_kid.kidY. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_gapT_ok). Qed.
Definition q_ex4_kid_kidO := ltac:(let b:=eval cbv delta [lin3ex4_kid.kidO] in lin3ex4_kid.kidO in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_ex4_kid_kidO_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex4_kid_kidO n0 z r=lin3ex4_kid.kidO n0 z r.
Proof. unfold q_ex4_kid_kidO,lin3ex4_kid.kidO. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition q_y03_kid_needT := ltac:(let b:=eval cbv delta [lin3y03_kid.needT] in lin3y03_kid.needT in let b:=eval pattern lin3y03_gap.gapT,lin3y03_gap.ogapT,lin3w48_fast.cutE,lin3w48_fast.direct,lin3y03_gap.liftT in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_gap_gapT q_y03_gap_ogapT q_w48_fast_cutE q_w48_fast_direct q_y03_gap_liftT) in exact r end).
Lemma q_y03_kid_needT_ok (k : nat) (r : lin3y03_level.RegLevel) (d : lin3y03_kid.needKind) : q_y03_kid_needT k r d=lin3y03_kid.needT k r d.
Proof. unfold q_y03_kid_needT,lin3y03_kid.needT. cbv zeta. eqs ltac:(rewrite ?q_y03_gap_gapT_ok,?q_y03_gap_ogapT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok,?q_y03_gap_liftT_ok). Qed.
Definition q_y03_kid_kidT := ltac:(let b:=eval cbv delta [lin3y03_kid.kidT] in lin3y03_kid.kidT in let b:=eval pattern lin3y03_level.commonT,lin3y03_kid.needT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_kid_needT) in exact r end).
Lemma q_y03_kid_kidT_ok (n0 z c : nat) (r : lin3y03_level.RegLevel) : q_y03_kid_kidT n0 z c r=lin3y03_kid.kidT n0 z c r.
Proof. unfold q_y03_kid_kidT,lin3y03_kid.kidT. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_kid_needT_ok). Qed.
Definition q_ex1_branch_switchT := ltac:(let b:=eval cbv delta [lin3ex1_branch.switchT] in lin3ex1_branch.switchT in let b:=eval pattern lin3y03_num.leT,lin3y03_num.gtT,lin3y03_num.rootT,lin3y03_level.paidF,lin3w48_fast.restF in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_num_leT q_y03_num_gtT q_y03_num_rootT q_y03_level_paidF q_w48_fast_restF) in exact r end).
Lemma q_ex1_branch_switchT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex1_branch_switchT n0 z r=lin3ex1_branch.switchT n0 z r.
Proof. unfold q_ex1_branch_switchT,lin3ex1_branch.switchT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_leT_ok,?q_y03_num_gtT_ok,?q_y03_num_rootT_ok,?q_y03_level_paidF_ok,?q_w48_fast_restF_ok). Qed.
Definition q_y03_level_extraT := ltac:(let b:=eval cbv delta [lin3y03_level.extraT] in lin3y03_level.extraT in let b:=eval pattern lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_y03_level_extraT_ok (k : nat) (r : lin3y03_level.RegLevel) : q_y03_level_extraT k r=lin3y03_level.extraT k r.
Proof. unfold q_y03_level_extraT,lin3y03_level.extraT. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition q_ex4_reg_dateK := ltac:(let b:=eval cbv delta [lin3ex4_reg.dateK] in lin3ex4_reg.dateK in let b:=eval pattern lin3y03_level.extraT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_level_extraT) in exact r end).
Lemma q_ex4_reg_dateK_ok (k : nat) (r : lin3y03_level.RegLevel) : q_ex4_reg_dateK k r=lin3ex4_reg.dateK k r.
Proof. unfold q_ex4_reg_dateK,lin3ex4_reg.dateK. cbv zeta. eqs ltac:(rewrite ?q_y03_level_extraT_ok). Qed.
Definition q_ex4_reg_prodT := ltac:(let b:=eval cbv delta [lin3ex4_reg.prodT] in lin3ex4_reg.prodT in let b:=eval pattern lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma q_ex4_reg_prodT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex4_reg_prodT n0 z r=lin3ex4_reg.prodT n0 z r.
Proof. unfold q_ex4_reg_prodT,lin3ex4_reg.prodT. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition q_x54_level_regT1 := ltac:(let b:=eval cbv delta [lin3x54_level.regT1] in lin3x54_level.regT1 in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_level_commonT) in exact r end).
Lemma q_x54_level_regT1_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_x54_level_regT1 n0 z r=lin3x54_level.regT1 n0 z r.
Proof. unfold q_x54_level_regT1,lin3x54_level.regT1. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok). Qed.
Definition q_x65_level_regT3 := ltac:(let b:=eval cbv delta [lin3x65_level.regT3] in lin3x65_level.regT3 in let b:=eval pattern lin3y03_level.commonT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_level_commonT) in exact r end).
Lemma q_x65_level_regT3_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_x65_level_regT3 n0 z r=lin3x65_level.regT3 n0 z r.
Proof. unfold q_x65_level_regT3,lin3x65_level.regT3. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok). Qed.
Lemma route_ext f g k r : (forall r,f r=g r) -> lin3y03_level.routeT f k r=lin3y03_level.routeT g k r.
Proof. intro H. unfold lin3y03_level.routeT,lin3y03_level.pinchT,lin3y03_level.foldT. rewrite !H. reflexivity. Qed.
Definition q_y03_level_regT (n0 z:nat) (r:lin3y03_level.RegLevel) : bool := let k:=lin3e221_loop.level (S n0) in
 if (if lin3y03_level.routeT lin3y03_level.anyT k r then q_y03_level_commonT n0 z r else false) then lin3y03_level.routeT (q_y03_level_extraT k) k r else false.
Lemma q_y03_level_regT_ok n0 z r : q_y03_level_regT n0 z r=lin3y03_level.regT n0 z r.
Proof. unfold q_y03_level_regT,lin3y03_level.regT. cbv zeta. rewrite q_y03_level_commonT_ok,(route_ext _ _ _ r (q_y03_level_extraT_ok _)). reflexivity. Qed.
Definition q_ex4_all_allT := ltac:(let b:=eval cbv delta [lin3ex4_all.allT] in lin3ex4_all.allT in let b:=eval pattern lin3ex4_kid.kidX,lin3ex4_kid.kidY,lin3ex4_kid.kidO,lin3y03_kid.kidT,lin3ex1_branch.switchT,lin3ex4_reg.prodT,lin3x54_level.regT1,lin3x65_level.regT3,lin3y03_level.regT in b in match b with ?G _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G q_ex4_kid_kidX q_ex4_kid_kidY q_ex4_kid_kidO q_y03_kid_kidT q_ex1_branch_switchT q_ex4_reg_prodT q_x54_level_regT1 q_x65_level_regT3 q_y03_level_regT) in exact r end).
Lemma q_ex4_all_allT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex4_all_allT n0 z r=lin3ex4_all.allT n0 z r.
Proof. unfold q_ex4_all_allT,lin3ex4_all.allT. cbv zeta. eqs ltac:(rewrite ?q_ex4_kid_kidX_ok,?q_ex4_kid_kidY_ok,?q_ex4_kid_kidO_ok,?q_y03_kid_kidT_ok,?q_ex1_branch_switchT_ok,?q_ex4_reg_prodT_ok,?q_x54_level_regT1_ok,?q_x65_level_regT3_ok,?q_y03_level_regT_ok). Qed.
Definition q_ex4_wide_allW := ltac:(let b:=eval cbv delta [lin3ex4_wide.allW] in lin3ex4_wide.allW in let b:=eval pattern lin3ex4_wide.kidW,lin3ex4_all.allT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex4_wide_kidW q_ex4_all_allT) in exact r end).
Lemma q_ex4_wide_allW_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_ex4_wide_allW n0 z r=lin3ex4_wide.allW n0 z r.
Proof. unfold q_ex4_wide_allW,lin3ex4_wide.allW. cbv zeta. eqs ltac:(rewrite ?q_ex4_wide_kidW_ok,?q_ex4_all_allT_ok). Qed.
Definition q_xd7_reg_rowL := ltac:(let b:=eval cbv delta [lin3xd7_reg.rowL] in lin3xd7_reg.rowL in let b:=eval pattern lin3y03_level.oddF,lin3w54_wfast.evenRowE,lin3w48_fast.direct,lin3w48_fast.restF in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_oddF q_w54_wfast_evenRowE q_w48_fast_direct q_w48_fast_restF) in exact r end).
Lemma q_xd7_reg_rowL_ok (k z : nat) (r : lin3y03_level.RegLevel) : q_xd7_reg_rowL k z r=lin3xd7_reg.rowL k z r.
Proof. unfold q_xd7_reg_rowL,lin3xd7_reg.rowL. cbv zeta. eqs ltac:(rewrite ?q_y03_level_oddF_ok,?q_w54_wfast_evenRowE_ok,?q_w48_fast_direct_ok,?q_w48_fast_restF_ok). Qed.
Definition q_xd7_reg_lowLevelT := ltac:(let b:=eval cbv delta [lin3xd7_reg.lowLevelT] in lin3xd7_reg.lowLevelT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3xd7_reg.rowL in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_xd7_reg_rowL) in exact r end).
Lemma q_xd7_reg_lowLevelT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xd7_reg_lowLevelT n0 z r=lin3xd7_reg.lowLevelT n0 z r.
Proof. unfold q_xd7_reg_lowLevelT,lin3xd7_reg.lowLevelT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?q_xd7_reg_rowL_ok). Qed.
Definition q_x92_level_tollT := ltac:(let b:=eval cbv delta [lin3x92_level.tollT] in lin3x92_level.tollT in let b:=eval pattern lin3y03_num.geT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_geT) in exact r end).
Lemma q_x92_level_tollT_ok (k : nat) (Q : BinNums.Z) : q_x92_level_tollT k Q=lin3x92_level.tollT k Q.
Proof. unfold q_x92_level_tollT,lin3x92_level.tollT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_geT_ok). Qed.
Definition q_x92_level_regT5 := ltac:(let b:=eval cbv delta [lin3x92_level.regT5] in lin3x92_level.regT5 in let b:=eval pattern lin3x92_level.tollT,lin3y03_level.commonT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_x92_level_tollT q_y03_level_commonT) in exact r end).
Lemma q_x92_level_regT5_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_x92_level_regT5 n0 z r=lin3x92_level.regT5 n0 z r.
Proof. unfold q_x92_level_regT5,lin3x92_level.regT5. cbv zeta. eqs ltac:(rewrite ?q_x92_level_tollT_ok,?q_y03_level_commonT_ok). Qed.
Definition q_xd8_reg_allR := ltac:(let b:=eval cbv delta [lin3xd8_reg.allR] in lin3xd8_reg.allR in let b:=eval pattern lin3ex4_wide.allW,lin3xd7_reg.lowLevelT,lin3x92_level.regT5 in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex4_wide_allW q_xd7_reg_lowLevelT q_x92_level_regT5) in exact r end).
Lemma q_xd8_reg_allR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xd8_reg_allR n0 z r=lin3xd8_reg.allR n0 z r.
Proof. unfold q_xd8_reg_allR,lin3xd8_reg.allR. cbv zeta. eqs ltac:(rewrite ?q_ex4_wide_allW_ok,?q_xd7_reg_lowLevelT_ok,?q_x92_level_regT5_ok). Qed.
