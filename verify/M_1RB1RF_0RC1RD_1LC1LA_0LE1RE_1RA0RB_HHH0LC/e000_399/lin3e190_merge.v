From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_orbit lin3e107_cons lin3e88_pure.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e82_word lin3e17_any lin3e15_psi lin3r20_round lin3e107_cfold lin3e88_law lin3r19_jump lin3e9_unit lin3r20_jumpc lin3e88_dec lin3e88_norm.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition scene F s l n g r :=
 cfgR l n (enc (fst (phiFN F s)))
 (tc (snd (phiFN F s)) *> [S0]^^g *> r).
Definition mass F s n g := n + cellsFN F s + g.
Definition offset F s g := (psi F s-Z.of_nat g)%Z.
Lemma catchup F s t l n m g h r : famOK F -> (s<=maxSN F)%N -> (t<=s)%N ->
 offset F s g = offset F t h -> mass F s n g = mass F t m h ->
 scene F s l n g r -[tm]->* scene F t l m h r.
Proof.
 intros A S0 H V M.
 pose proof (used_psi F s (s-t) A S0 ltac:(lia)) as U.
 replace (s-(s-t))%N with t in U by lia. unfold offset in V.
 destruct (phi_jump_N F s (s-t) (N.of_nat g) l n r A S0 ltac:(lia) ltac:(lia)) as [j [_ R]].
 rewrite Nat2N.id in R. replace (s-(s-t))%N with t in R by lia.
 replace (N.to_nat (N.of_nat g - usedFN F s (s-t))) with h in R by lia.
 unfold mass in M. unfold psi in V.
 replace (3*N.to_nat (s-t)+n) with m in R by lia.
 exact (without_counter _ _ _ _ R).
Qed.
Definition packet k A W l n g r := cfgK k A W l n ([S0]^^g *> r).
Definition full k A W n g := n + cl k A W + g.
Definition room W g := 12*List.length W <= g /\ (12*Z.of_nat (List.length W) <= Ew W)%Z.
Lemma settle k A W n g : hok A=true -> W<>[] -> room W g ->
 exists Y m h, okG Y /\ (1<=idx Y)%N /\ List.length Y=List.length W /\
 (Ew Y - Z.of_nat h = Ew W - Z.of_nat g)%Z /\
 full k A Y m h = full k A W n g /\
 forall l r, packet k A W l n g r -[tm]->* packet k A Y l m h r.
Proof.
 intros H X [G B].
 pose proof (fun l r => norm_run _ _ _ _ l n r H (inOK_k k W X) X B) as M.
 destruct (M 0inf 0inf) as [_ [OK [J [L [E [C [D _]]]]]]].
 set (j := tnorm (3*List.length W) W) in *.
 set (Y := itw j W) in *.
 set (u := lin3e88_pure.ckW W Y) in *.
 assert (R: forall l r, packet k A W l n g r -[tm]->*
    packet k A Y l (3*j+n) (g-u) r).
 { intros l r. unfold packet,cfgK.
   replace g with (u+(g-u)) at 1 by lia. rewrite zeros_add.
   exact (proj1 (M l ([S0]^^(g-u) *> r))). }
 exists Y,(3*j+n),(g-u). repeat split;try assumption;try lia.
 pose proof (conserve_K k A W n ([S0]^^g) k A Y (3*j+n) ([S0]^^(g-u)) R) as Q.
 rewrite !lin3e107_cons.len_p1 in Q. exact Q.
Qed.
Definition normal (A:list nat) q T := match A with [] => FE q T | _ => FO q T end.
Definition degree (A:list nat) q w :=
 match A with [] => idx w | a::_ => stOf q (Nat.eqb a 0) (idx w) end.
Definition bias (A:list nat) q T :=
 let F := normal A q T in
 match A with
 | [] => (2 * Z.of_nat q - Z.of_N (baseF F))%Z
 | a::_ => Kc F (regN (Nat.eqb a 0))
 end.
Lemma identify A q T w : hok A=true -> okG w -> List.length w=q -> (1<=idx w)%N ->
 T=tE \/ T=t1 ->
 let F := normal A q T in let s := degree A q w in
 famOK F /\ (s<=maxSN F)%N /\ phiFN F s = ((2::A)++dg w++[0],T) /\
 psi F s = (Ew w + bias A q T)%Z.
Proof.
 intros H G L J HT. destruct (okG_blk w G) as [_ [U X]]. rewrite L in U,X.
 destruct A as [|a [|b A]]; [| |discriminate].
 - pose proof (psi_fam_G (FE q T) (idx w) HT ltac:(cbn [maxSN];lia) U) as E.
   unfold offF in E. cbn [levF rrF hdF isOdd] in E. rewrite X,Ew_Ev in E.
   cbn [normal degree bias]. split; [exact HT|]. split; [cbn [maxSN];lia|]. split.
   + cbn [phiFN]. rewrite <-lin3d31_orbit.phiE_N. unfold phiE. rewrite <-blkN_eq,N2Nat.id,X. reflexivity.
   + lia.
 - assert (a=hdd (a=?0)) by (destruct a as [|[|a]]; [reflexivity|reflexivity|discriminate]).
   set (b := (a=?0)) in *. set (i := stOf q b (idx w)) in *.
   destruct (stOf_spec q b _ U J) as [D [R [O M]]]. fold i in D,R,O,M.
   assert (P:rrF (FO q T) i=idx w) by exact R.
   pose proof (psi_fam_G (FO q T) i HT M ltac:(rewrite P;exact U)) as E.
   rewrite P in E. cbn [levF] in E. rewrite X,Ew_Ev in E.
   pose proof (stOf_phi q b _ U J) as Y. fold i in Y. rewrite X,<-H0 in Y.
   cbn [normal degree bias]. fold b i. split; [exact HT|]. split; [exact M|]. split.
   + exact (f_equal (fun z=>(z,T)) Y).
   + unfold Kc. change (offF (FO q t1) i) with (offF (FO q T) i) in O.
     change (hdF (FO q t1) i) with (hdF (FO q T) i) in D.
     rewrite D,O in E. cbn [offR levF isOdd] in E |- *. lia.
Qed.
Definition data k A q V B W n g :=
 W<>[] /\ hok A=true /\ List.length W=q /\ room W g /\
 (Ew W - Z.of_nat g = V)%Z /\ full k A W n g = B.
Theorem discard k A q V B W n g l r : k<>KV -> data k A q V B W n g ->
 let F := normal A q (kT k) in
 exists s m h, famOK F /\ (s<=maxSN F)%N /\
 offset F s h = (V + bias A q (kT k))%Z /\ mass F s m h = B /\
 packet k A W l n g r -[tm]->* scene F s l m h r.
Proof.
 intros K [N [H [L [G [P E]]]]] F.
 destruct (settle k _ _ n _ H N G) as (Y & m & h & OK & J & LY & EY & MY & R).
 assert (T:kT k=tE \/ kT k=t1) by (destruct k;cbn;auto).
 rewrite L in LY. destruct (identify _ _ _ _ H OK LY J T) as [U [D [X Z]]].
 fold F in U,D,X,Z. exists (degree A q Y),m,h. split; [exact U|]. split; [exact D|].
 split; [unfold offset;lia|].
 assert (Q:isV k=false) by (destruct k;cbn;congruence).
 split.
 - unfold mass,cellsFN. rewrite X. unfold full,cl in MY,E. rewrite Q in MY,E.
   rewrite <- E,<- MY. reflexivity.
 - unfold scene. rewrite X. specialize (R l r). unfold packet,cfgK in R |- *. rewrite Q in R |- *. exact R.
Qed.
