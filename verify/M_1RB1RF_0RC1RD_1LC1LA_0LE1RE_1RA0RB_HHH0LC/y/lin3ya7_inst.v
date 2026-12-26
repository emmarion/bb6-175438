(* lin3ya7_inst, by hand (stage lin3ya7): INSTANCES of the interfaces of lin3ya7_rest.
   root side : rootSecond: the occupied root Low / High of cut remainder 1 (contact <= 4X, the band test of lin3xt1) gives a root law, so it goes with every stop kind; rootAll: ordinary, empty, lean and that root.
   table side: every tableLinked table (tall and unpaid rows, lin3xt0) is a tableGiven table: the lean root over links (K7) for every stop kind.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e257_measured lin3e259_index lin3e573_order lin3f27_fold lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3ex6_open lin3x03_mid lin3x08_plug lin3x08_ready lin3xs6_z_xb7_link lin3xt1_lroot lin3ya0_width lin3ya0_z_xg2_level lin3ya0_z_xe5_level lin3ya0_z_xg2_root lin3ya8_z_xt0_lkind lin3ya8_z_xt0_lrest lin3ya8_z_xt0_tall lin3ya8_z_xt1_lguard lin3ya8_z_xt1_lnum.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_base lin3xg2_level lin3ya7_roots lin3ya7_rest.
Import ListNotations.
Local Open Scope nat_scope.
Theorem given_linked N m CR QE : lin3ya8_z_xt0_lkind.rowsLinked N m CR QE -> rowsGiven N m CR QE.
Proof.
 intros (lc & lt & qs & hc & P & g & ws & all & fs & Orb & Sh & Len & Gr & Fr & La). do 8 eexists. split;[exact Orb|]. split;[exact Sh|]. split;[exact Len|]. split;[exact Gr|].
 intros f0 lo hi Lo Hi. rewrite <-(La (f0,3)). exact (lin3ya8_z_xt0_tall.links_ok all fs 10 _ (f0,3) lo hi (Fr f0) Lo Hi).
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Theorem given_linked_table tab : lin3ya8_z_xt0_lrest.tableLinked tab -> tableGiven tab.
Proof. intros T N r m CR QE K V Lf Li Ro Lt Es Ee H. exact (given_linked N m CR QE (T N r m CR QE K V Lf Li Ro (Z.le_refl _) Lt Es Ee H)). Qed.
Definition rootSecond (N:nat) (r:LineLevel) : bool := match lR r with Ordinary => false | _ => if Nat.eqb (lT r) 1 then lin3ya8_z_xt1_lnum.bandT (level N) (2*lM r+6)%Z else false end.
Theorem second_gives : rootGives rootSecond.
Proof.
 intros N r m L K HD V H Lt Room Late Zero. unfold rootSecond in H.
 assert (H':lR r<>Ordinary /\ lT r=1 /\ lin3ya8_z_xt1_lnum.bandT (level N) (2*lM r+6)%Z=true).
 { destruct (lR r);try discriminate H;(split;[discriminate|]);destruct (Nat.eqb (lT r) 1) eqn:E;try discriminate H;(split;[apply Nat.eqb_eq;exact E|exact H]). }
 destruct H' as (NO & E1 & B). assert (Es:startAt r m=S (4*m+13)) by (unfold startAt,lin3x03_mid.cutDate;rewrite E1;destruct (lR r);[congruence|clear;lia..]).
 rewrite Es in *. destruct (lin3ya8_z_xt1_lnum.band_ok (level N) (2*m+6) (2*lM r+6)%Z K ltac:(clear - V;lia) B) as (Li & Ov & Rt & Lw).
 replace (S (2*(2*m+6))) with (4*m+13) in Li,Ov,Rt,Lw by (clear;lia).
 assert (Ba:lin3xt1_lroot.bandAt N m). { split;[exact Li|]. split;[exact Ov|]. split;[exact (conj (lin3x08_plug.odd_one m) Rt)|]. replace (4*m+14) with (S (4*m+13)) by (clear;lia). exact Lt. }
 assert (ED:lin3x03_mid.cutDate m 2=S (4*m+13)) by (unfold lin3x03_mid.cutDate;clear;lia).
 pose proof (lin3xt1_lroot.band_ready_at N m K Ba) as Rd. pose proof (lin3xt1_lroot.root_band N m K HD Ba (fun Q HQ=>Room Q (le_S _ _ HQ))) as Rp. rewrite ED in Rd,Rp.
 destruct (lin3ya8_z_xt1_lguard.line_slot N m K Li Lw) as (Sl & Fr). split.
 - do 3 eexists. exact (law_second N m _ _ K Rd Rp Sl Fr Lw).
 - intros Q HQ. apply Li. clear - HQ. lia.
Qed.
(* one root test for all roots with a law; C = 3 low roots are not here: their rows are bumped *)
Definition rootAll : nat->LineLevel->bool := rootOr lin3ya0_z_xe5_level.rootT32 rootSecond.
Theorem all_gives : rootGives rootAll.
Proof. exact (root_or _ _ (root_three _ lin3ya0_z_xg2_root.root32_sound) second_gives). Qed.
End WidthS.
