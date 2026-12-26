From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3e15_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e17_val lin3e17_word lin3e17_law lin3e17_ret lin3m2_ahalf lin3t_round lin3e20_asc lin3e22_aend lin3e24_end lin3e24_law lin3e24_coord lin3e35_hcr lin3e35_kap lin3e35_wok lin3e35_cst lin3e28_merge lin3e40_w4 lin3e525_tick lin3e767_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e772_res lin3e775_bill lin3e775_short lin3e775_end lin3e775_finish lin3e775_walk lin3e775_drop lin3e775_base lin3v04_land lin3v04_base lin3e108_end lin3e772_index lin3xd9_head.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
Definition mergeTok ka x := mergeAim ka x-scale (PK ka).
Definition mergeStart ka x := shortToken (PK ka-1) (PK ka) (mergeTok ka x).
Definition mergePaid ka x := shortCost (PK ka-1) (PK ka) (mergeTok ka x).
(* the head run: a trail head object with contact marker H = 6L_P directly in front of a whole train P *)
Theorem merge_run ka d s n G w r Rr l0 Bs :
 let P:=PK ka in let q:=(P-1)%nat in let x:=UKg P-d in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> 0<=mergeAim ka x -> 2*mergeAim ka x<scale P ->
 (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N -> UKg P-Z.of_N (G-bOf (S P) s)=d ->
 LandP q (Z.to_N (UKg q-d)) -> 0<=UKg q-d ->
 (4100<=w)%N -> mergePaid ka x<=Z.of_N w-4 -> 0<=3*d+8 -> r=den Rr 0inf ->
 5<=mergeStart ka x /\
 Arr l0 Bs P s n G (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat w) *> r))) -[tm]->+
 Walk l0 (Z.to_N (3*d+14)::(6*LpN P+2)%N::(6+3*s+n)%N::Bs) (Z.to_N (mergeStart ka x))
  (sRuns (WOv (q+P+3))++(S0,Z.to_N (Z.of_N w-4-mergePaid ka x))::Rr).
Proof.
 intros P q x K Mod Pos Low Hs Hb Hd HL Hr0 W Room D0 ->.
 destruct (scaleP ka K) as (r & R & H & H3 & B). fold P in R,H,H3.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 pose proof (LpN_ge5 P ltac:(lia)) as L5.
 (* first descent, contact marker *)
 assert (Hge:(4096<=6*LpN P)%N).
 { pose proof (pow4_L P) as E. fold (scale (S P)) in E.
   assert (scale 9<=scale (S P)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   change (scale 9) with 262144 in *. lia. }
 set (g0:=(G-bOf (S P) s)%N) in *.
 assert (Eg:Z.of_N g0=UKg (S q)-d) by (rewrite <-R;lia).
 destruct (fresh_gap q g0 d ltac:(lia) Eg ltac:(lia)) as [Hb1 Er].
 set (f:=freshN (S q)) in *.
 assert (Er':(g0-bOf (S q) f)%N=Z.to_N (UKg q-d)) by lia.
 rewrite <-Er' in HL.
 pose proof (fun l rr => e9_unit q ltac:(lia) f 2 g0 (6*LpN P) l rr (fresh_le (S q)) Hb1 HL Hge) as U. cbv zeta in U.
 set (rr0:=(g0-bOf (S q) f)%N) in *.
 destruct (U 0inf 0inf) as (Hs' & _ & EU & EO & _).
 set (s':=exS q rr0) in *. set (n':=exN q rr0) in *.
 pose proof (KR_UKg q ltac:(lia)) as EKR. pose proof (KR_KU q ltac:(lia)) as EKU.
 set (G2:=(6*LpN P-4)%N).
 set (T:=lowAim q s' G2).
 assert (Res:reserve q T=UKg q-(4*(UKg P-x)+12-6*Z.of_N (LpN P))).
 { unfold T. rewrite <-(descent_gap q s' G2 ltac:(lia) ltac:(unfold G2;lia)). unfold x,G2. lia. }
 pose proof (token_aim ka x K) as TA. cbv zeta in TA. fold P in TA.
 replace (P-1)%nat with q in TA by lia. specialize (TA T Res).
 assert (ET:T=mergeTok ka x) by (unfold mergeTok;fold P;rewrite R in *;lia).
 assert (Sm:2*(5*Z.of_nat q+14)<=scale P).
 { pose proof (pow4_L q) as E. fold (scale (S q)) in E. pose proof (LpN_lin q). rewrite R. lia. }
 assert (R6:6<=reserve q T).
 { pose proof (kapG_le 3 q). unfold reserve. rewrite R in Low. rewrite <-TA in Low. rewrite R in Sm. lia. }
 destruct (child_top q ltac:(lia)) as (Ok & Len & _ & Id & _).
 set (G3:=Z.to_N (reserve q T)).
 assert (HA:aim (childWord q) G3=mergeAim ka x).
 { rewrite <-TA. apply child_shift;[lia|unfold G3;lia|unfold G3;lia]. }
 pose proof (through_switch ka x (childWord q) G3) as Th. cbv zeta in Th. fold P in Th.
 replace (P-1)%nat with q in Th by lia.
 specialize (Th K Mod Pos Low Ok Len Id ltac:(unfold G3;lia) HA).
 assert (Size:(4*N.of_nat (2*P+1)+7<=4^N.of_nat (hK ka))%N).
 { destruct (base_seed ka x 33 K Mod) as (_ & Gd). fold P in Gd.
   destruct (Gd Pos) as (_ & _ & (_ & _ & S0 & _) & _). exact S0. }
 assert (Bl:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N G3= -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold G3. rewrite Z2N.id by lia. unfold reserve. lia. }
 destruct (finish_through P (hK ka) q P T _ (childWord q) G3 2 (3*d+14) ltac:(lia) ltac:(lia) Size
   ltac:(lia) ltac:(lia) ltac:(unfold G3;lia) HA Th Bl) as (i & m & Bill & Fin).
 rewrite <-TA in Bill.
 destruct (short_walk q P T (3*d+14) i m w ((6*LpN P+2)%N::(6+3*s+n)%N::Bs) l0 Rr Bill W ltac:(lia)
   ltac:(rewrite ET;unfold mergePaid in Room;fold P in Room;replace (P-1)%nat with q in Room by lia;exact Room)) as (T5 & Wk).
 unfold mergeStart,mergePaid. fold P. replace (P-1)%nat with q by lia. rewrite <-ET.
 split;[exact T5|].
 eapply evstep_progress_trans;[|exact Wk].
 (* the path *)
 pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
 destruct (lin3s3_fdesc.flevel_spec (S P) t1 s G _ (ls l0 (btoks Bs)) (N.to_nat n)
   (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat w) *> den Rr 0inf)))
   (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
 unfold Arr. eapply evstep_trans;[exact R1|]. clear R1.
 fold g0. replace (S P-1)%nat with (S q) by lia.
 pose proof (U (ls (ls l0 (btoks Bs)) [2;6+3*N.to_nat s+N.to_nat n]%nat)
   (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat w) *> den Rr 0inf))) as (_ & _ & _ & _ & R2).
 cbn [trailR].
 replace (2 * Lp (S q) - 2)%nat with (N.to_nat f) by (unfold f,freshN;rewrite Nat2N.id;reflexivity).
 eapply evstep_trans;[exact R2|]. clear R2.
 replace (6+3*N.to_nat f+N.to_nat 2)%nat with (N.to_nat (6*LpN P+2)).
 2:{ pose proof (fresh_block (S q)) as F. fold f in F. rewrite <-R in F. rewrite LpN_eq. lia. }
 set (l1:=ls (ls (ls l0 (btoks Bs)) _) _).
 assert (El:l1=ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs))).
 { unfold l1. rewrite !btoks_cons,!ls_app3. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia. reflexivity. }
 rewrite El. set (l2:=ls l0 _).
 assert (LB:3*d+14=label s' n') by (unfold label;lia).
 refine (evstep_trans _ _ _ _ (low_descent q s' n' G2 P ltac:(lia) Hs' ltac:(unfold G2;lia)
    ltac:(fold T;lia) l2 (Dd *> [S0]^^(N.to_nat w) *> den Rr 0inf)) _).
 fold T. rewrite <-LB. unfold freshAt.
 replace (Z.to_nat (reserve q T)) with (N.to_nat G3) by (unfold G3;lia).
 exact (progress_evstep _ _ _ (Fin w l2 (den Rr 0inf) W)).
Qed.
