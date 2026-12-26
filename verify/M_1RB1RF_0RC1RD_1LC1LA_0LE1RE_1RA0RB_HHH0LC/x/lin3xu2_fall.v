(* lin3xu2_fall: THE CASCADE, strip index j a variable (part law, shape B of lin3exu Q41).
   later j q n T v : from a dropped marker v (register size q, n train markers ahead, value T < 0), j more drops: the markers left and the final state.
   later_run    : the machine does it, any j (induction on j; one step is lin3xu2_seek.next_drop).
   later_closed : the final marker index and value are those of `seek` started from the seed raised by `raise q j` (strip j = strip 0 at a lowered price).
   short_end    : from the last dropped marker the shorter child is built (15 (s + 2 4^(r+1)) >= 8 4^p): both cases of lin3xt9_core in one.
   place_end    : or the register falls as a whole train of its own size (value T <= -(8 L_q + 6)). *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3d40_bridge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.

Fixpoint later (j q n:nat) (T v:Z) : list Z * (nat*nat*Z*Z) :=
 match j with
 | O => ([],(q,n,T,v))
 | S i => let '(u,Y,w):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
          let '(ws,f):=later i (q-1+(n-u)) u Y w in (v::ws,f)
 end.
Definition leftOf (ws:list Z) : list N := rev (map Z.to_N ws).
Definition allSeeds p h s := forall c r,(h<r)%nat -> digits p h (s+c*scale (S r)) /\ (0<=s+c*scale (S r) -> good p h (s+c*scale (S r))).
Lemma windowed_all P h x s : windowed P h x -> reseed P h x s -> allSeeds P h s.
Proof. intros W R c r H. exact (window_seed P h x _ W (reseed_add P h x s c r R H)). Qed.
Lemma allSeeds_up p h s r : allSeeds p h s -> (S h<r)%nat -> allSeeds p h (s+2*scale (S r)).
Proof.
 intros A H c r' H'. destruct (Nat.le_ge_cases r r') as [L|L].
 - destruct (scale_div (S r) (S r') ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2+c*v)*scale (S r)) by (rewrite V;ring).
   apply A;lia.
 - destruct (scale_div (S r') (S r) ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2*v+c)*scale (S r')) by (rewrite V;ring).
   apply A;lia.
Qed.

Theorem later_run p h : (2<=h)%nat -> forall j r s n T v,
 allSeeds p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> 15*(s+raise r j)<8*scale p ->
 let '(ws,(q1,u,Y,w)):=later j (r+(p-n)) n T v in
 halted p h (s+raise r j) (r-j) u Y w /\ q1=(r-j+(p-u))%nat /\ (u<=n)%nat /\ length ws=j /\ Forall (fun m=>6<=m) ws /\
 forall l rr,freshAt (r+(p-n)) n T v l rr -[tm]->* freshAt q1 u Y w (ls l (btoks (leftOf ws))) rr.
Proof.
 intro H2. induction j as [|j IH];intros r s n T v Sd R0 St Top.
 - cbn [later raise]. rewrite Z.add_0_r,Nat.sub_0_r. split;[exact St|]. split;[reflexivity|]. split;[lia|]. split;[reflexivity|].
   split;[constructor|]. intros l rr. apply evstep_refl.
 - cbn [later]. cbn [raise] in Top |- *. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (next_drop p h s r n T v (fun c=>Sd c r ltac:(lia)) ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 Run1].
   assert (V6:6<=v) by (unfold halted in St;tauto).
   assert (Bn:(n<=p)%nat) by (unfold halted in St;lia).
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (allSeeds_up p h s r Sd ltac:(lia)) ltac:(lia) St1 ltac:(lia)).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;lia).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as (St2 & Q1 & Lu & Len & All & Run2).
   replace (s+(2*scale (S r)+raise (r-1) j)) with (s+2*scale (S r)+raise (r-1) j) by ring.
   replace (r-S j)%nat with (r-1-j)%nat by lia.
   split;[exact St2|]. split;[exact Q1|]. split;[lia|]. split;[cbn [length];lia|]. split;[constructor;assumption|].
   intros l rr. eapply evstep_trans;[apply Run1|].
   unfold leftOf in *. cbn [map rev]. rewrite btoks_app,ls_app3.
   replace (ls l (btoks [Z.to_N v])) with (ls l [2%nat;Z.to_nat v]) by (cbn [btoks flat_map app];do 3 f_equal;lia).
   apply Run2.
Qed.

Lemma seek_stop n : forall T v,let '(u,Y,_):=seek n T v in u=O \/ Y<0.
Proof. induction n as [|n IH];intros T v;cbn [seek];[left;reflexivity|]. destruct (Z.ltb_spec T 0);[right;assumption|apply IH]. Qed.
Lemma seek_again u Y w : u=O \/ Y<0 -> fst (seek u Y w)=(u,Y).
Proof. intros [E|N];[subst u;reflexivity|]. destruct u;cbn [seek];[reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) N). reflexivity. Qed.
Theorem later_closed j : forall q n T v,(j<=q)%nat -> n=O \/ T<0 ->
 let '(ws,(q1,u,Y,w)):=later j q n T v in
 (u,Y)=fst (seek n (T+raise q j) 0) /\ q1=(q-j+(n-u))%nat.
Proof.
 induction j as [|j IH];intros q n T v J Neg.
 - cbn [later raise]. rewrite Z.add_0_r,(seek_again _ _ _ Neg). split;[reflexivity|lia].
 - cbn [later raise].
   pose proof (seek_shift (raise (q-1) j) (raise_nonneg _ _) n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) 0) as Sh.
   pose proof (seek_stop n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as St.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   specialize (IH (q-1+(n-u0))%nat u0 Y0 w0 ltac:(lia) St).
   pose proof (seek_le u0 (Y0+raise (q-1+(n-u0)) j) 0) as Lu.
   destruct (later j (q-1+(n-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as [E Q]. rewrite <-E in Lu. cbn [fst] in Lu. split;[|lia].
   rewrite E. rewrite (raise_scale (n-u0) j (q-1)) by lia.
   rewrite Z.mul_1_r in Sh. rewrite Z.add_assoc,Sh. reflexivity.
Qed.

(* the last marker: the shorter child *)
Definition shortEnd q n T v := exists i m,bill q n T true (T+scale (S q)) i m /\
 forall g l rr,(4100<=g)%N -> freshAt q n T v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Theorem short_end p h s r n T v :
 (2<=h)%nat -> allSeeds p h s -> (h<r<=p)%nat -> halted p h s r n T v -> 8*scale p<=15*(s+2*scale (S r)) ->
 shortEnd (r+(p-n)) n T v.
Proof.
 intros H2 Sd R0 St Slope. set (q:=(r+(p-n))%nat). unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & A).
 pose proof (scale_pos (S r)) as Sr. pose proof (scale_pos n) as Sn. pose proof (scale_pos p) as Sp.
 destruct (Sd 0 r ltac:(lia)) as [D0 G0]. rewrite Z.mul_0_l,Z.add_0_r in D0,G0.
 destruct (Sd 1 r ltac:(lia)) as [D1 G1]. rewrite Z.mul_1_l in D1,G1.
 destruct (Sd 2 r ltac:(lia)) as [_ G2]. specialize (G2 ltac:(lia)).
 assert (Size:(4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N).
 { destruct D0 as (_ & d0 & z0 & _ & _ & _ & M). apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia. }
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & _ & Id & _).
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 set (g0:=Z.to_N (reserve q T)) in *.
 assert (Eg:Z.to_nat (reserve q T)=N.to_nat g0) by (unfold g0;lia).
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N g0= -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold g0. rewrite Z2N.id by lia. unfold reserve. lia. }
 assert (Up:scale (p-n)*scale (S r)=scale (S q)) by (rewrite <-scale_add;f_equal;unfold q;lia).
 destruct (Z_le_gt_dec (8*scale p) (15*(s+scale (S r)))) as [Hi|Lo].
 - pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr) Hi) as Sl. rewrite Up in Sl.
   assert (Sh:shiftable p h s r) by (split;[lia|exact (conj D0 (conj G0 (G1 ltac:(lia))))]).
   destruct (lower_narrow p h s r (p-n) n q T Sh (proj1 Tr)
     eq_refl ltac:(lia) Sl N1) as [Pos Cl].
   destruct (finish_child p h q n T true (T+scale (S q)) (childWord q) g0 2 v ltac:(lia) Size ltac:(unfold q;lia)
     ltac:(unfold q;lia) Ok Len Id ltac:(unfold g0;lia) A Pos Cl ltac:(change (hdd true) with O;lia)) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
 - pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(lia)) as Tr1. rewrite Up in Tr1.
   pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr1) ltac:(lia)) as Sl. rewrite Up in Sl.
   assert (G3:good p h (s+scale (S r)+scale (S r))) by (replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) by ring;exact G2).
   assert (Sh:shiftable p h (s+scale (S r)) r) by (split;[lia|exact (conj D1 (conj G1 G3))]).
   assert (J:through h q n (childWord q) g0).
   { refine (run_short p h _ r Sh n (p-n) q (childWord q) g0 _ eq_refl ltac:(lia) Ok Len Id
       ltac:(unfold g0;lia) _ _).
     - rewrite A. exact (proj1 Tr1).
     - rewrite A. exact Sl.
     - rewrite A. lia. }
   destruct (finish_switch p h q n T _ (childWord q) g0 2 v ltac:(lia) Size ltac:(unfold q;lia) ltac:(unfold q;lia)
     ltac:(unfold g0;lia) A J B) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
Qed.
Lemma short_cost P q n T i m :
 (q+n<=2*P)%nat -> bill q n T true (T+scale (S q)) i m ->
 shortCost q n T<=256*scale P*scale P+18*Z.of_nat P+40.
Proof.
 intros J (I & _ & V). fold (shortE q n T) in V. unfold shortCost. cbv zeta.
 replace (q+n+3)%nat with (S (q+n+2)) in * by lia.
 pose proof (pow4_L (S (q+n+2))) as L. fold (scale (S (S (q+n+2)))) in L.
 assert (B:scale (S (S (q+n+2)))<=scale (4+(P+P))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 rewrite !scale_add in B. change (scale 4) with 256 in B.
 rewrite psiE_gen. pose proof (kapG_le 1 (q+n+2)). pose proof (proj1 (cOv_spec (S (q+n+2)))).
 unfold psi in V. nia.
Qed.

(* the last marker: the register falls as a train of its own size q in front of the n old markers *)
Theorem place_end p q n T v l Bs g R :
 (1<=q<=2*p)%nat -> (1<=n)%nat -> T< -marginSize p -> T+8*Z.of_N (LpN q)+6<=0 -> 6<=v -> ge2 Bs ->
 freshAt q n T v (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (N.of_nat (6*Lp q+2)) (trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) (runsA n (Some g) R))).
Proof.
 intros Q N1 M Fall V6 HB. pose proof (reserve_big p q T ltac:(lia) M) as Rs.
 set (Rt:=runsA n (Some g) R).
 assert (E:End24 (Z.to_N v::Bs) (q-1) (freshN q) 2 (Z.to_N (reserve q T)) (den Rt 0inf) (Z.to_N v::Bs) (N.of_nat (6*Lp q+2))
    (trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) Rt))).
 { pose proof (UKg_gen q ltac:(lia)) as K. unfold UKg in K. change (lin3e9_inv.kap q) with (kapG 3 q) in K.
   pose proof (kapG_le 3 q) as K3. unfold reserve in Rs |- *.
   assert (KD:0<=Uout q+Kd q) by (rewrite K;pose proof (LpN_lin q);lia).
   refine (E_free (Z.to_N v::Bs) q (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8-Uout q) (Z.to_N (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8)) _ Rt ltac:(lia) _ _ _);lia. }
 destruct (end24_run l _ _ _ _ _ _ _ _ _ E ltac:(constructor;[lia|exact HB])) as (Run & _ & _).
 unfold Arr in Run. unfold freshAt.
 change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs) in Run. rewrite ls_app3 in Run.
 replace (S (q-1)) with q in Run by lia. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) in Run by lia.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Run by lia.
 replace (N.to_nat (freshN q)) with (2*Lp q-2)%nat in Run by (pose proof (fresh_block q);lia). rewrite child_entry in Run by lia.
 unfold Rt in Run at 1. rewrite denA_some in Run by lia. exact Run.
Qed.
